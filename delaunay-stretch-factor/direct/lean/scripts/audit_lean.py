#!/usr/bin/env python3
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ENV = os.environ.copy()
ENV["PATH"] = f"{os.path.expanduser('~')}/.elan/bin:" + ENV.get("PATH", "")

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*axiom\b", re.MULTILINE)),
    ("unsafe", re.compile(r"^\s*unsafe\b", re.MULTILINE)),
    ("implemented_by", re.compile(r"@\[.*implemented_by")),
    ("extern", re.compile(r"@\[.*extern\b")),
]

def strip_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i:i+2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)

def scan_files():
    files = sorted([ROOT / "DelaunayDirect.lean"] + list((ROOT / "DelaunayDirect").rglob("*.lean")))
    files = [f for f in files if f.exists()]
    total_lines = 0
    findings = []
    for f in files:
        raw = f.read_text(encoding="utf-8", errors="replace")
        total_lines += len(raw.splitlines())
        clean = strip_comments(raw)
        for label, pat in FORBIDDEN_PATTERNS:
            for m in pat.finditer(clean):
                line_no = clean[:m.start()].count("\n") + 1
                findings.append((str(f.relative_to(ROOT)), line_no, label))
    return files, total_lines, findings

def run_lake_build():
    from collections import deque
    tail = deque(maxlen=40)
    proc = subprocess.Popen(
        ["lake", "--log-level=error", "build"],
        cwd=ROOT,
        env=ENV,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
    )
    assert proc.stdout is not None
    for line in proc.stdout:
        tail.append(line.rstrip("\n"))
    rc = proc.wait()
    return rc, "\n".join(tail), ""

def check_main_axioms():
    main_file = ROOT / "DelaunayDirect" / "Main.lean"
    if not main_file.exists():
        return False, "DelaunayDirect/Main.lean is missing"
    snippet = "import DelaunayDirect.Main\n#print axioms DelaunayDirect.exact_direct_delaunay_stretch\n"
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=ROOT,
        env=ENV,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        return False, f"axiom check failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}"
    out = proc.stdout.strip()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out)
    if not m:
        if "does not depend on any axioms" in out:
            return True, out
        return False, f"unexpected #print axioms output: {out}"
    used = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = used - allowed
    if extra:
        return False, f"disallowed axioms detected: {sorted(extra)} (full: {out})"
    return True, out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict-final", action="store_true")
    ap.add_argument("--no-build", action="store_true")
    args = ap.parse_args()

    files, total_lines, findings = scan_files()
    print(f"LEAN_FILES={len(files)} TOTAL_LINES={total_lines} FORBIDDEN_HITS={len(findings)}")
    for rel, ln, label in findings[:30]:
        print(f"  FORBIDDEN [{label}] {rel}:{ln}")

    build_ok = True
    if not args.no_build:
        rc, out, err = run_lake_build()
        build_ok = (rc == 0)
        print(f"LAKE_BUILD={'OK' if build_ok else 'FAIL'} (rc={rc})")
        if not build_ok:
            tail = (out + "\n" + err).strip().splitlines()[-30:]
            print("\n".join(tail))

    axiom_ok = True
    if args.strict_final:
        axiom_ok, msg = check_main_axioms()
        print(f"FINAL_AXIOM_AUDIT={'OK' if axiom_ok else 'FAIL'}: {msg}")

    if not build_ok or findings or (args.strict_final and not axiom_ok):
        sys.exit(1)
    sys.exit(0)

if __name__ == "__main__":
    main()
