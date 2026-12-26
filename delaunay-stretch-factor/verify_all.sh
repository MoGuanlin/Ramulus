#!/usr/bin/env bash
# Runs the 14 programs that verify the numerical steps of the two proofs. README.md in this folder
# names the sections of the proofs that use each program. Set PYTHON to choose the interpreter.
set -u
cd "$(dirname "${BASH_SOURCE[0]}")/verification" || exit 1
PYTHON="${PYTHON:-python3}"

if ! "$PYTHON" -c 'import sys, flint, sympy; sys.exit(sys.version_info < (3, 11))' 2>/dev/null; then
  echo "The programs need Python 3.11 or later, python-flint 0.8.0 and SymPy 1.12. To install the packages, run:"
  echo "  $PYTHON -m pip install -r delaunay-stretch-factor/verification/requirements.txt"
  exit 1
fi

log="$(mktemp)"
trap 'rm -f "$log"' EXIT
count=0

run() {  # run FOLDER PROGRAM [OPTION]
  local folder="$1" start="$SECONDS"
  shift
  count=$((count + 1))
  printf '%2d/14  %-46s' "$count" "$folder/$1"
  if (cd "$folder" && "$PYTHON" -B "$@") >"$log" 2>&1 && grep -q '^PASS' "$log"; then
    printf 'PASS  %3d s\n' "$((SECONDS - start))"
  else
    printf 'FAIL\n'
    cat "$log"
    exit 1
  fi
}

run equations replay.py
run equations symbolic_checks.py

run chains section05/certify_geometry.py --replay
run chains section06/certify_terminal.py --replay
run chains section06/symbolic_checks.py --replay
run chains section07/certify.py
run chains section12/certify.py

run direct section03/certify_window.py
run direct section05/verify.py
run direct section06/verify.py
run direct section07/verify.py
run direct section14/certify_continuation.py
run direct section14/certify_support.py
run direct section15/verify.py

echo "All 14 programs passed."
