#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

bash "$ROOT/chains/verify_all.sh"
bash "$ROOT/direct/verify_all.sh"
echo "All Delaunay stretch-factor numerical verification suites passed."
