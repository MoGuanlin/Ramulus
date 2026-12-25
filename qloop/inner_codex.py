"""The launcher behind ``runs/<run>/inner/bin/codex`` (see ``qloop.inner``)."""
import os
import re
import sys

_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


def read_secrets(path):
    out = {}
    try:
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
    except OSError:
        return out
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        if line.startswith("export "):
            line = line[len("export "):].strip()
        name, _, value = line.partition("=")
        name, value = name.strip(), value.strip()
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
            value = value[1:-1]
        if _NAME.match(name) and value:
            out[name] = value
    return out


def find(real, path_var, self_dir):
    if os.path.dirname(real):
        return real
    for d in (path_var or "").split(os.pathsep):
        if not d or os.path.abspath(d) == self_dir:
            continue
        cand = os.path.join(d, real)
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return None


def main(argv):
    opts, rest = {}, []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--":
            rest = argv[i + 1:]
            break
        if a in ("--home", "--codex", "--secrets", "--skip") and i + 1 < len(argv):
            opts[a[2:]] = argv[i + 1]
            i += 2
            continue
        print(f"qloop inner_codex: unknown argument {a!r}", file=sys.stderr)
        return 2
    if "home" not in opts or "codex" not in opts:
        print("usage: inner_codex.py --home DIR --codex PATH [--secrets FILE] [--skip DIR] -- ARGS...", file=sys.stderr)
        return 2
    env = dict(os.environ)
    env["CODEX_HOME"] = opts["home"]
    for k, v in read_secrets(opts.get("secrets") or "").items():
        if not env.get(k):
            env[k] = v
    skip = opts.get("skip") or ""
    real = find(opts["codex"], env.get("PATH"), os.path.abspath(skip) if skip else "")
    if not real:
        print(f"qloop inner_codex: cannot find {opts['codex']!r} on PATH", file=sys.stderr)
        return 127
    try:
        os.execve(real, [real] + rest, env)
    except OSError as exc:
        print(f"qloop inner_codex: cannot start {real}: {exc}", file=sys.stderr)
        return 127


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
