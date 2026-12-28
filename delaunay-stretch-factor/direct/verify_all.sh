#!/usr/bin/env bash
set -u
cd "$(dirname "${BASH_SOURCE[0]}")/verification" || exit 1
PYTHON="${PYTHON:-python3}"

if ! "$PYTHON" -c 'import sys, flint, sympy; sys.exit(sys.version_info < (3, 11))' 2>/dev/null; then
  echo "The programs need Python 3.11 or later, python-flint 0.8.0 and SymPy 1.12. To install the packages, run:"
  echo "  $PYTHON -m pip install -r verification/requirements.txt"
  exit 1
fi

count=0
total=10

run() {
  local folder="$1" start="$SECONDS" output
  shift
  count=$((count + 1))
  printf '%2d/%d  %-46s' "$count" "$total" "$folder/$1"
  if output="$(cd "$folder" && "$PYTHON" -B "$@" 2>&1)" && grep -q '^PASS' <<< "$output"; then
    printf 'PASS  %3d s\n' "$((SECONDS - start))"
  else
    printf 'FAIL\n%s\n' "$output"
    exit 1
  fi
}

run . lean_hypotheses.py

run equations replay.py
run equations symbolic_checks.py

run direct section03/certify_window.py
run direct section05/verify.py
run direct section06/verify.py
run direct section07/verify.py
run direct section14/certify_continuation.py
run direct section14/certify_support.py
run direct section15/verify.py

echo "All $total programs passed."
