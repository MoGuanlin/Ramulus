#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MODE="${1:-all}"

run_lean_certs() {
  echo "[direct] Running lean_certificates/matching_root/verify.py..."
  (cd "$ROOT/verification/lean_certificates/matching_root" && python3 -B verify.py)

  echo "[direct] Running lean_certificates/profile_continuation/{profile,scalar,faces}.py..."
  (cd "$ROOT/verification/lean_certificates/profile_continuation" && python3 -B profile.py && python3 -B scalar.py && python3 -B faces.py)

  echo "[direct] Running lean_certificates/strip_certification/strip.py..."
  (cd "$ROOT/verification/lean_certificates/strip_certification" && python3 -B strip.py)

  echo "[direct] Running lean_certificates/price_bridge/verify.py (C++17)..."
  (cd "$ROOT/verification/lean_certificates/price_bridge" && python3 -B verify.py)
}

run_paper() {
  echo "[direct] Running paper/verify.py (Section 8 & Table 4)..."
  (cd "$ROOT/verification/paper" && python3 -I verify.py)
}

case "$MODE" in
  all)
    run_lean_certs
    run_paper
    ;;
  --lean-only)
    run_lean_certs
    ;;
  --paper-only)
    run_paper
    ;;
  *)
    echo "Usage: bash verify_all.sh [all|--lean-only|--paper-only]" >&2
    exit 2
    ;;
esac

echo "[direct] Selected numerical checks passed."
