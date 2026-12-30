#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "[chains] Running upper_bound/verify.py (Appendix A.1-A.3)..."
(cd "$ROOT/verification/upper_bound" && python3 -B verify.py)

echo "[chains] Running lower_bound/verify.py (Appendix A.4-A.5)..."
(cd "$ROOT/verification/lower_bound" && python3 -B verify.py)

echo "[chains] Running integer_tolerance/tolerance.py 1/1000 --threshold-only (Section 12)..."
(cd "$ROOT/verification/integer_tolerance" && python3 -B tolerance.py 1/1000 --threshold-only)

echo "[chains] All numerical checks passed."
