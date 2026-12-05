#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
opsh -- Mini-shell en Python (Systèmes d'Exploitation, UIR/ESIN)

Fonctionnalités :
  * REPL (prompt "opsh> "), historique (flèches + builtin `past`), complétion (Tab)
  * Builtins renommés : go quit path say info past osinfo (+ export unset jobs fg bg)
  * Alias : list show copy move del newdir newfile  (-> ls cat cp mv rm mkdir touch)
  * Redirections  >  >>  <      Pipes : ->  (au lieu de |)
  * Arrière-plan (&), signaux SIGINT / SIGCHLD / SIGTSTP, job control (jobs fg bg)
  * Variables : $VAR ${VAR} $? $! $$ $0..$9, export, NOM=valeur
  * Substitution : $(...) et `...`      Jokers : * ? [..]      Tilde : ~
  * Fichier de démarrage ~/.opshrc
  * Mode script : opsh script.opsh  (if/else/fi, for/done, while/done)

Appels système utilisés directement : fork, execvp, waitpid, pipe, dup2,
open, setpgid, tcsetpgrp, kill/killpg, chdir.
"""
import glob
import os
import re
import signal
import sys

try:
    import readline          # historique + complétion (Linux/macOS)
except ImportError:          # pragma: no cover
    readline = None

PROMPT = "opsh> "
HISTFILE = os.path.expanduser("~/.opsh_history")
RCFILE = os.path.expanduser("~/.opshrc")

# Table des alias : commande opsh -> vraie commande
ALIASES = {
    "list": "ls", "show": "cat", "copy": "cp", "move": "mv",
    "del": "rm", "newdir": "mkdir", "newfile": "touch",
}

# --------------------------------------------------------------------------
# État global du shell
# --------------------------------------------------------------------------
VARS = {}             # variables du shell (non exportées par défaut)
HISTORY = []          # historique pour le builtin `past`
JOBS = []             # liste des jobs (premier plan, arrière-plan, stoppés)
LAST_STATUS = 0       # $?
LAST_BG_PID = 0       # $!
INTERACTIVE = False   # True si stdin est un terminal
SHELL_PGID = os.getpgrp()


class ShellError(Exception):
    """Erreur de syntaxe ou d'exécution signalée à l'utilisateur."""


# ==========================================================================
# 1. Variables et substitutions
# ==========================================================================
ASSIGN_RE = re.compile(r"^[A-Za-z_]\w*=")
VAR_RE = re.compile(r"[A-Za-z_]\w*|\d")


def get_var(name):
    """Valeur d'une variable (spéciales : ? ! $)."""
    if name == "?":
        return str(LAST_STATUS)
    if name == "!":
        return str(LAST_BG_PID) if LAST_BG_PID else ""
    if name == "$":
        return str(os.getpid())
    if name in VARS:
        return VARS[name]
    return os.environ.get(name, "")


def set_var(name, value):
    """Affecte une variable ; si elle est déjà exportée, l'environnement suit."""
    VARS[name] = value
    if name in os.environ:
        os.environ[name] = value


def command_substitution(cmdline):
    """$(...) : exécute cmdline dans un processus fils, capture sa sortie via un pipe."""
    global INTERACTIVE
    sys.stdout.flush()
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:                                  # --- fils ---
        INTERACTIVE = False
        JOBS.clear()
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        os.close(r)
        os.dup2(w, 1)                             # stdout -> pipe
        os.close(w)
        try:
            st = run_line(cmdline)
        except SystemExit as e:
            st = e.code if isinstance(e.code, int) else 0
        except BaseException:
            st = 1
        try:
            sys.stdout.flush()
        except OSError:
            pass
        os._exit(st & 0xFF)
    os.close(w)                                   # --- père ---
    chunks = []
    while True:
        data = os.read(r, 4096)
        if not data:
            break
        chunks.append(data)
    os.close(r)
    os.waitpid(pid, 0)                            # évite un zombie
    return b"".join(chunks).decode(errors="replace").rstrip("\n")


def expand_dollar(line, i):
    """Traite $... ou `...` à la position i. Retourne (texte, nouvel_index)."""
    c = line[i]
    if c == "`":
        j = line.find("`", i + 1)
        if j < 0:
            raise ShellError("backtick non fermé")
        return command_substitution(line[i + 1:j]), j + 1
    nxt = line[i + 1] if i + 1 < len(line) else ""
    if nxt == "(":
        depth, j = 1, i + 2
        while j < len(line) and depth:
            if line[j] == "(":
                depth += 1
            elif line[j] == ")":
                depth -= 1
            j += 1
        if depth:
            raise ShellError("'$(' non fermé")
        return command_substitution(line[i + 2:j - 1]), j
    if nxt == "{":
        j = line.find("}", i + 2)
        if j < 0:
            raise ShellError("'${' non fermé")
        return get_var(line[i + 2:j]), j + 1
    if nxt and nxt in "?!$":
        return get_var(nxt), i + 2
    m = VAR_RE.match(line, i + 1)
    if m:
        return get_var(m.group()), m.end()
    return "$", i + 1                             # '$' littéral


# ==========================================================================
# 2. Analyse de la ligne : découpage en instructions, tokens, commandes
# ==========================================================================
def split_statements(line):
    """Découpe sur ';' et '&' (hors guillemets, $(...), backticks).
    Retourne [(texte, séparateur)] ; séparateur '&' = arrière-plan."""
    out, buf = [], []
    q = None            # None ou '"' ou "'"
    depth = 0           # profondeur de $( )
    bt = False          # dans des backticks
    i, n = 0, len(line)
    while i < n:
        c = line[i]
        if q == "'":
            buf.append(c)
            if c == "'":
                q = None
        else:
            if c == "\\" and i + 1 < n:
                buf.append(c)
                buf.append(line[i + 1])
                i += 2
                continue
            if c == "'" and q is None and not bt:
                q = "'"
            elif c == '"':
                q = None if q == '"' else '"'
            elif c == "$" and i + 1 < n and line[i + 1] == "(":
                depth += 1
                buf.append("$(")
                i += 2
                continue
            elif c == ")" and depth > 0:
                depth -= 1
            elif c == "`":
                bt = not bt
            elif (c == "#" and q is None and depth == 0 and not bt
                  and (not buf or buf[-1] in " \t")):
                break                              # commentaire
            elif c in ";&" and q is None and depth == 0 and not bt:
                out.append(("".join(buf), c))
                buf = []
                i += 1
                continue
            buf.append(c)
        i += 1
    if "".join(buf).strip():
        out.append(("".join(buf), ""))
    return out


def tokenize(line):
    """Transforme une instruction en tokens, en effectuant les expansions.
    Tokens : ('w', texte, jokers_possibles) ou ('op', '->' | '>' | '>>' | '<')."""
    toks, cur = [], []
    started = quoted = False

    def flush():
        nonlocal cur, started, quoted
        if started:
            text = "".join(cur)
            if not quoted and text.startswith("~"):
                text = os.path.expanduser(text)
            toks.append(("w", text, not quoted))
        cur, started, quoted = [], False, False

    i, n = 0, len(line)
    while i < n:
        c = line[i]
        if c in " \t\n":
            flush()
            i += 1
        elif c == "#" and not started:
            break
        elif c == "'":                            # tout est littéral
            j = line.find("'", i + 1)
            if j < 0:
                raise ShellError("quote ' non fermée")
            cur.append(line[i + 1:j])
            started = quoted = True
            i = j + 1
        elif c == '"':                            # expansions permises
            i += 1
            started = quoted = True
            while True:
                if i >= n:
                    raise ShellError('quote " non fermée')
                d = line[i]
                if d == '"':
                    i += 1
                    break
                if d == "\\" and i + 1 < n and line[i + 1] in '"\\$`':
                    cur.append(line[i + 1])
                    i += 2
                elif d in "$`":
                    val, i = expand_dollar(line, i)
                    cur.append(val)
                else:
                    cur.append(d)
                    i += 1
        elif c == "\\":
            if i + 1 < n:
                cur.append(line[i + 1])
                started = quoted = True
            i += 2
        elif c in "$`":                           # expansion hors guillemets
            val, i = expand_dollar(line, i)
            if val == "":
                continue
            if val[0].isspace():
                flush()
            for k, piece in enumerate(val.split()):
                if k:
                    flush()                       # découpage en mots
                cur.append(piece)
                started = True
            if val[-1].isspace():
                flush()
        elif c == "-" and line.startswith("->", i):
            flush()
            toks.append(("op", "->"))
            i += 2
        elif c == ">":
            flush()
            if line.startswith(">>", i):
                toks.append(("op", ">>"))
                i += 2
            else:
                toks.append(("op", ">"))
                i += 1
        elif c == "<":
            flush()
            toks.append(("op", "<"))
            i += 1
        else:
            cur.append(c)
            started = True
            i += 1
    flush()
    return toks


class Cmd:
    """Une commande simple : arguments + redirections."""

    def __init__(self):
        self.argv = []
        self.stdin = None      # fichier pour <
        self.stdout = None     # fichier pour > ou >>
        self.append = False


def glob_expand(text, globbable):
    if globbable and any(ch in text for ch in "*?["):
        return sorted(glob.glob(text)) or [text]
    return [text]


def parse(tokens):
    """Tokens -> liste de Cmd reliées par des pipes '->'."""
    cmds = [Cmd()]
    i = 0
    while i < len(tokens):
        t = tokens[i]
        if t[0] == "w":
            cmds[-1].argv.extend(glob_expand(t[1], t[2]))
        elif t[1] == "->":
            if not cmds[-1].argv:
                raise ShellError("commande manquante avant '->'")
            cmds.append(Cmd())
        else:                                     # redirection
            op = t[1]
            i += 1
            if i >= len(tokens) or tokens[i][0] != "w":
                raise ShellError(f"fichier attendu après '{op}'")
            if op == "<":
                cmds[-1].stdin = tokens[i][1]
            else:
                cmds[-1].stdout = tokens[i][1]
                cmds[-1].append = (op == ">>")
        i += 1
    if not cmds[-1].argv:
        if len(cmds) > 1:
            raise ShellError("commande manquante après '->'")
        if cmds[0].stdin or cmds[0].stdout:
            raise ShellError("commande manquante")
        return []
    return cmds


# ==========================================================================
# 3. Jobs, signaux, terminal
# ==========================================================================
class Job:
    def __init__(self, jid, pgid, pids, text):
        self.id = jid
        self.pgid = pgid
        self.pids = list(pids)
        self.alive = set(pids)      # processus pas encore terminés
        self.stopped = set()        # processus stoppés (Ctrl-Z)
        self.text = text
        self.state = "running"      # running | stopped | done
        self.fg = False
        self.status = 0
        self.notified = False


def update_job(job, pid, st):
    """Met à jour l'état d'un job à partir d'un statut renvoyé par waitpid."""
    if os.WIFSTOPPED(st):
        job.stopped.add(pid)
    elif os.WIFCONTINUED(st):
        job.stopped.discard(pid)
    else:                                         # terminé ou tué par signal
        job.alive.discard(pid)
        job.stopped.discard(pid)
        if pid == job.pids[-1]:
            job.status = (os.WEXITSTATUS(st) if os.WIFEXITED(st)
                          else 128 + os.WTERMSIG(st))
    if not job.alive:
        job.state = "done"
    elif job.alive <= job.stopped:
        job.state = "stopped"
    else:
        job.state = "running"


def on_sigchld(signum, frame):
    """SIGCHLD : récolte les jobs d'arrière-plan terminés (évite les zombies).
    Les jobs de premier plan sont gérés par wait_fg()."""
    for job in list(JOBS):
        if job.fg or job.state == "done":
            continue
        while True:
            try:
                pid, st = os.waitpid(-job.pgid, os.WNOHANG | os.WUNTRACED
                                     | os.WCONTINUED)
            except ChildProcessError:
                job.alive.clear()
                job.state = "done"
                break
            except OSError:
                break
            if pid == 0:
                break
            update_job(job, pid, st)


def give_terminal(pgid):
    """Donne le terminal au groupe de processus pgid (si interactif)."""
    if INTERACTIVE:
        try:
            os.tcsetpgrp(0, pgid)
        except OSError:
            pass


def wait_fg(job):
    """Attend un job de premier plan (ou son arrêt par Ctrl-Z)."""
    job.fg = True
    give_terminal(job.pgid)
    while job.state == "running":
        try:
            pid, st = os.waitpid(-job.pgid, os.WUNTRACED)
        except KeyboardInterrupt:                 # SIGINT reçu par le shell
            try:
                os.killpg(job.pgid, signal.SIGINT)
            except OSError:
                pass
            continue
        except ChildProcessError:
            job.alive.clear()
            job.state = "done"
            break
        update_job(job, pid, st)
        if os.WIFSIGNALED(st) and os.WTERMSIG(st) == signal.SIGINT:
            sys.stdout.write("\n")
    give_terminal(SHELL_PGID)
    job.fg = False
    if job.state == "stopped":
        job.notified = True
        print(f"\n[{job.id}]+  Stopped\t{job.text}")
        return 128 + signal.SIGTSTP
    if job in JOBS:
        JOBS.remove(job)
    return job.status


def notify_jobs():
    """Avant chaque prompt : signale les jobs d'arrière-plan finis/stoppés."""
    for j in list(JOBS):
        if j.fg:
            continue
        if j.state == "done":
            tag = "Done" if j.status == 0 else f"Exit {j.status}"
            print(f"[{j.id}]+  {tag}\t{j.text}")
            JOBS.remove(j)
        elif j.state == "stopped" and not j.notified:
            print(f"[{j.id}]+  Stopped\t{j.text}")
            j.notified = True


def next_job_id():
    return max((j.id for j in JOBS), default=0) + 1


# ==========================================================================
# 4. Exécution : fork / dup2 / pipe / execvp
# ==========================================================================
def apply_redirs(cmd):
    """Applique < > >> avec open() + dup2() sur les descripteurs 0 et 1."""
    if cmd.stdin:
        try:
            fd = os.open(cmd.stdin, os.O_RDONLY)
        except OSError as e:
            raise ShellError(f"{cmd.stdin}: {e.strerror}")
        os.dup2(fd, 0)
        os.close(fd)
    if cmd.stdout:
        flags = os.O_WRONLY | os.O_CREAT | (os.O_APPEND if cmd.append else os.O_TRUNC)
        try:
            fd = os.open(cmd.stdout, flags, 0o644)
        except OSError as e:
            raise ShellError(f"{cmd.stdout}: {e.strerror}")
        os.dup2(fd, 1)
        os.close(fd)


def reset_signals():
    """Le fils exec'é doit retrouver les comportements par défaut."""
    for s in (signal.SIGINT, signal.SIGTSTP, signal.SIGTTIN, signal.SIGTTOU,
              signal.SIGCHLD, signal.SIGPIPE):
        signal.signal(s, signal.SIG_DFL)


def child_main(cmd):
    """Code du processus fils : redirections puis exec (ou builtin). Ne retourne pas."""
    name = cmd.argv[0]
    code = 0
    try:
        apply_redirs(cmd)
        if name in BUILTINS:                      # builtin dans un pipeline/arrière-plan
            code = BUILTINS[name](cmd.argv[1:])
        else:
            prog = ALIASES.get(name, name)
            os.execvp(prog, [prog] + cmd.argv[1:])   # remplace l'image du processus
    except SystemExit as e:
        code = e.code if isinstance(e.code, int) else 0
    except ShellError as e:
        print(f"opsh: {e}", file=sys.stderr)
        code = 1
    except OSError as e:                          # échec de execvp
        if e.errno == 2:
            print(f"opsh: {name}: commande introuvable", file=sys.stderr)
            code = 127
        else:
            print(f"opsh: {name}: {e.strerror}", file=sys.stderr)
            code = 126
    except BaseException:
        code = 1
    try:
        sys.stdout.flush()
        sys.stderr.flush()
    except OSError:
        pass
    os._exit(code & 0xFF)


def launch(cmds, text, background):
    """Crée un processus par commande, relié par des pipes, dans un même groupe."""
    sys.stdout.flush()
    sys.stderr.flush()
    pgid, pids = 0, []
    prev_r = None
    for idx, cmd in enumerate(cmds):
        last = idx == len(cmds) - 1
        r = w = None
        if not last:
            r, w = os.pipe()
        pid = os.fork()
        if pid == 0:                              # --- fils ---
            os.setpgid(0, pgid)                   # pgid 0 => nouveau groupe
            reset_signals()
            if prev_r is not None:
                os.dup2(prev_r, 0)                # stdin <- pipe précédent
            if w is not None:
                os.dup2(w, 1)                     # stdout -> pipe suivant
            for fd in (prev_r, r, w):             # fermer les extrémités inutiles
                if fd is not None:
                    os.close(fd)
            child_main(cmd)
        if pgid == 0:                             # --- père ---
            pgid = pid
        try:
            os.setpgid(pid, pgid)                 # double appel : évite la course
        except OSError:
            pass
        pids.append(pid)
        if prev_r is not None:
            os.close(prev_r)
        if w is not None:
            os.close(w)
        prev_r = r
    job = Job(next_job_id(), pgid, pids, text)
    JOBS.append(job)
    return job


def run_builtin_in_parent(cmd):
    """Un builtin seul s'exécute dans le shell lui-même (sinon `go` serait sans effet :
    chdir ne modifie que le processus courant). Les redirections sont appliquées
    puis restaurées."""
    sys.stdout.flush()
    saved = [os.dup(0), os.dup(1)]
    try:
        apply_redirs(cmd)
        return BUILTINS[cmd.argv[0]](cmd.argv[1:])
    finally:
        try:
            sys.stdout.flush()
        except OSError:
            pass
        os.dup2(saved[0], 0)
        os.dup2(saved[1], 1)
        for fd in saved:
            os.close(fd)


def execute(cmds, text, background):
    global LAST_BG_PID
    if len(cmds) == 1 and not background:
        c = cmds[0]
        if all(ASSIGN_RE.match(a) for a in c.argv):      # NOM=valeur
            for a in c.argv:
                k, v = a.split("=", 1)
                set_var(k, v)
            return 0
        if c.argv[0] in BUILTINS:
            return run_builtin_in_parent(c)
    job = launch(cmds, text, background)
    if background:
        LAST_BG_PID = job.pids[-1]
        print(f"[{job.id}] {LAST_BG_PID}")
        return 0
    return wait_fg(job)


def run_line(line):
    """Exécute une ligne (plusieurs instructions séparées par ; ou &)."""
    global LAST_STATUS
    for text, sep in split_statements(line):
        text = text.strip()
        if not text:
            continue
        try:
            cmds = parse(tokenize(text))          # expansions faites ici, juste avant l'exécution
            if cmds:
                LAST_STATUS = execute(cmds, text, sep == "&")
        except ShellError as e:
            print(f"opsh: {e}", file=sys.stderr)
            LAST_STATUS = 1
    return LAST_STATUS


# ==========================================================================
# 5. Builtins
# ==========================================================================
def bi_go(args):                                  # cd
    target = args[0] if args else os.environ.get("HOME", "/")
    if target == "-":
        target = os.environ.get("OLDPWD", ".")
        print(target)
    try:
        old = os.getcwd()
    except OSError:
        old = ""
    try:
        os.chdir(os.path.expanduser(target))
    except OSError as e:
        print(f"go: {target}: {e.strerror}", file=sys.stderr)
        return 1
    os.environ["OLDPWD"] = old
    os.environ["PWD"] = os.getcwd()
    return 0


def bi_quit(args):                                # exit
    code = LAST_STATUS
    if args:
        try:
            code = int(args[0])
        except ValueError:
            print("quit: argument numérique requis", file=sys.stderr)
            code = 2
    raise SystemExit(code)


def bi_path(args):                                # pwd
    print(os.getcwd())
    return 0


def bi_say(args):                                 # echo
    newline = True
    if args and args[0] == "-n":
        newline, args = False, args[1:]
    sys.stdout.write(" ".join(args) + ("\n" if newline else ""))
    return 0


def bi_info(args):                                # help
    print("""opsh -- mini-shell (Systèmes d'Exploitation, UIR/ESIN)
Builtins :
  go [dir]       change de répertoire (cd)      path    affiche le répertoire (pwd)
  say [-n] txt   affiche du texte (echo)        past    historique (history)
  info           cette aide (help)              quit [n] quitte (exit)
  osinfo         informations sur le cours
  export N[=V]   exporte une variable           unset N supprime une variable
  jobs | fg [%n] | bg [%n]   gestion des jobs
Alias : list=ls show=cat copy=cp move=mv del=rm newdir=mkdir newfile=touch
Syntaxe :
  a -> b -> c    pipe (équivalent de |)         > fichier / >> fichier / < fichier
  cmd &          arrière-plan                   cmd1 ; cmd2   séquence
  $VAR ${VAR} $? $! $(cmd) `cmd`                NOM=valeur
Script : opsh script.opsh   (if/else/fi, for x in ... / while ... + done)""")
    return 0


def bi_past(args):                                # history
    for i, line in enumerate(HISTORY, 1):
        print(f"{i:5}  {line}")
    return 0


def bi_osinfo(args):
    print("Systèmes d'Exploitation -- UIR/ESIN")
    return 0


def bi_export(args):
    if not args:
        for k, v in sorted(os.environ.items()):
            print(f"export {k}={v}")
        return 0
    for a in args:
        if "=" in a:
            k, v = a.split("=", 1)
            VARS[k] = v
        else:
            k = a
        os.environ[k] = VARS.get(k, os.environ.get(k, ""))
    return 0


def bi_unset(args):
    for k in args:
        VARS.pop(k, None)
        os.environ.pop(k, None)
    return 0


def find_job(args):
    live = [j for j in JOBS if not j.fg and j.state != "done"]
    if not args:
        return live[-1] if live else None
    try:
        jid = int(args[0].lstrip("%"))
    except ValueError:
        return None
    return next((j for j in live if j.id == jid), None)


def bi_jobs(args):
    for j in JOBS:
        if not j.fg:
            label = {"running": "Running", "stopped": "Stopped", "done": "Done"}[j.state]
            print(f"[{j.id}]  {label}\t{j.text}")
    return 0


def resume(job):
    """Envoie SIGCONT au groupe du job."""
    job.stopped.clear()
    job.state = "running"
    job.notified = False
    try:
        os.killpg(job.pgid, signal.SIGCONT)
    except OSError:
        pass


def bi_fg(args):
    job = find_job(args)
    if not job:
        print("fg: pas de tel job", file=sys.stderr)
        return 1
    print(job.text)
    job.fg = True                                 # avant SIGCONT : le handler l'ignore
    resume(job)
    return wait_fg(job)


def bi_bg(args):
    job = find_job(args)
    if not job:
        print("bg: pas de tel job", file=sys.stderr)
        return 1
    resume(job)
    print(f"[{job.id}]+ {job.text} &")
    return 0


BUILTINS = {
    "go": bi_go, "quit": bi_quit, "path": bi_path, "say": bi_say,
    "info": bi_info, "past": bi_past, "osinfo": bi_osinfo,
    "export": bi_export, "unset": bi_unset,
    "jobs": bi_jobs, "fg": bi_fg, "bg": bi_bg,
}


# ==========================================================================
# 6. Scripts : if / for / while
# ==========================================================================
def strip_kw(text, kw):
    """Retire un '; then' / '; do' final."""
    return re.sub(r"\s*;\s*" + kw + r"\s*$", "", text).strip()


def skip_kw(lines, i, kw):
    """Saute un mot-clé (then/do) placé seul sur la ligne suivante."""
    j = i
    while j < len(lines) and not lines[j].strip():
        j += 1
    if j < len(lines) and lines[j].strip() == kw:
        return j + 1
    return i


def parse_block(lines, i, terms):
    """Construit l'arbre d'un bloc jusqu'à un mot de `terms`. Retourne (nœuds, i)."""
    nodes = []
    while i < len(lines):
        raw = lines[i].strip()
        if not raw or raw.startswith("#"):
            i += 1
            continue
        word = raw.split(None, 1)[0]
        if word in terms:
            return nodes, i
        if word in ("fi", "done", "else", "then", "do"):
            raise ShellError(f"'{word}' inattendu")
        if word == "if":
            cond = strip_kw(raw[2:], "then")
            i = skip_kw(lines, i + 1, "then")
            then, i = parse_block(lines, i, ("else", "fi"))
            if i >= len(lines):
                raise ShellError("'fi' manquant")
            els = []
            if lines[i].strip().split()[0] == "else":
                els, i = parse_block(lines, i + 1, ("fi",))
                if i >= len(lines):
                    raise ShellError("'fi' manquant")
            nodes.append(("if", cond, then, els))
            i += 1
        elif word == "for":
            m = re.match(r"for\s+([A-Za-z_]\w*)\s+in\b(.*)$", raw)
            if not m:
                raise ShellError("syntaxe: for VAR in mots...")
            words = strip_kw(m.group(2), "do")
            i = skip_kw(lines, i + 1, "do")
            body, i = parse_block(lines, i, ("done",))
            if i >= len(lines):
                raise ShellError("'done' manquant")
            nodes.append(("for", m.group(1), words, body))
            i += 1
        elif word == "while":
            cond = strip_kw(raw[5:], "do")
            i = skip_kw(lines, i + 1, "do")
            body, i = parse_block(lines, i, ("done",))
            if i >= len(lines):
                raise ShellError("'done' manquant")
            nodes.append(("while", cond, body))
            i += 1
        else:
            nodes.append(("cmd", raw))
            i += 1
    return nodes, i


def exec_nodes(nodes):
    st = 0
    for n in nodes:
        kind = n[0]
        if kind == "cmd":
            st = run_line(n[1])
        elif kind == "if":
            st = exec_nodes(n[2] if run_line(n[1]) == 0 else n[3])
        elif kind == "for":
            words = [w for t in tokenize(n[2]) if t[0] == "w"
                     for w in glob_expand(t[1], t[2])]
            for w in words:
                set_var(n[1], w)
                st = exec_nodes(n[3])
        elif kind == "while":
            while run_line(n[1]) == 0:
                st = exec_nodes(n[2])
    return st


def run_file(path, args=()):
    """Exécute un script (mode `opsh script.opsh` ou ~/.opshrc)."""
    try:
        with open(path, encoding="utf-8") as f:
            lines = f.read().splitlines()
    except OSError as e:
        print(f"opsh: {path}: {e.strerror}", file=sys.stderr)
        return 127
    VARS["0"] = path
    for k, a in enumerate(args, 1):
        VARS[str(k)] = a
    try:
        nodes, _ = parse_block(lines, 0, ())
        exec_nodes(nodes)
    except ShellError as e:
        print(f"opsh: {path}: {e}", file=sys.stderr)
        return 2
    return LAST_STATUS


# ==========================================================================
# 7. Terminal, complétion, REPL
# ==========================================================================
_COMMANDS = None
_MATCHES = []


def command_names():
    """Builtins + alias + exécutables du PATH (mis en cache)."""
    global _COMMANDS
    if _COMMANDS is None:
        names = set(BUILTINS) | set(ALIASES)
        for d in os.environ.get("PATH", "").split(":"):
            try:
                names.update(f for f in os.listdir(d)
                             if os.access(os.path.join(d, f), os.X_OK))
            except OSError:
                pass
        _COMMANDS = sorted(names)
    return _COMMANDS


def completer(text, state):
    global _MATCHES
    if state == 0:
        before = readline.get_line_buffer()[:readline.get_begidx()]
        if before.strip() == "" or before.rstrip().endswith("->"):
            _MATCHES = [c for c in command_names() if c.startswith(text)]
        else:
            found = sorted(glob.glob(os.path.expanduser(text) + "*"))
            _MATCHES = [f + "/" if os.path.isdir(f) else f for f in found]
    return _MATCHES[state] if state < len(_MATCHES) else None


def setup_readline():
    if not readline:
        return
    readline.set_completer(completer)
    readline.set_completer_delims(" \t\n;&<>")
    if "libedit" in (readline.__doc__ or ""):
        readline.parse_and_bind("bind ^I rl_complete")
    else:
        readline.parse_and_bind("tab: complete")
    readline.set_history_length(1000)
    try:
        readline.read_history_file(HISTFILE)
        with open(HISTFILE, encoding="utf-8", errors="replace") as f:
            HISTORY.extend(l.rstrip("\n") for l in f if l.strip())
    except OSError:
        pass


def setup_terminal():
    """Le shell ignore Ctrl-Z et les signaux de terminal ; il prend la main sur le tty."""
    global SHELL_PGID
    signal.signal(signal.SIGTSTP, signal.SIG_IGN)
    signal.signal(signal.SIGTTIN, signal.SIG_IGN)
    signal.signal(signal.SIGTTOU, signal.SIG_IGN)
    try:
        os.setpgid(0, 0)
    except OSError:
        pass
    SHELL_PGID = os.getpgrp()
    give_terminal(SHELL_PGID)


def cleanup():
    """À la sortie : sauvegarde l'historique, envoie SIGHUP aux jobs restants."""
    for j in JOBS:
        if j.state != "done":
            try:
                os.killpg(j.pgid, signal.SIGHUP)
                os.killpg(j.pgid, signal.SIGCONT)
            except OSError:
                pass
    if readline and INTERACTIVE:
        try:
            readline.write_history_file(HISTFILE)
        except OSError:
            pass


def repl():
    if os.path.exists(RCFILE):
        run_file(RCFILE)
    while True:
        if INTERACTIVE:
            notify_jobs()
        try:
            line = input(PROMPT if INTERACTIVE else "")
        except EOFError:
            if INTERACTIVE:
                print()
            break
        except KeyboardInterrupt:                 # Ctrl-C au prompt : nouvelle ligne
            print()
            continue
        if not line.strip():
            continue
        HISTORY.append(line)
        try:
            run_line(line)
        except KeyboardInterrupt:
            print()


def main():
    global INTERACTIVE
    try:
        sys.stdout.reconfigure(errors="replace")
    except (AttributeError, ValueError):
        pass
    signal.signal(signal.SIGCHLD, on_sigchld)
    args = sys.argv[1:]
    code = 0
    try:
        if args:                                  # mode script
            code = run_file(args[0], args[1:])
        else:                                     # mode interactif
            INTERACTIVE = sys.stdin.isatty()
            if INTERACTIVE:
                setup_terminal()
                setup_readline()
            repl()
            code = LAST_STATUS
    except SystemExit as e:
        code = e.code if isinstance(e.code, int) else 0
    finally:
        cleanup()
    sys.exit(code)


if __name__ == "__main__":
    main()
