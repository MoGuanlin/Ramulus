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
total=8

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

run chains section05/certify_geometry.py --replay
run chains section06/certify_terminal.py --replay
run chains section06/symbolic_checks.py --replay
run chains section07/certify.py
run chains section12/certify.py

echo "All $total programs passed."
