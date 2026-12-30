#!/usr/bin/env bash
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
for proof in chains direct; do
  echo "== $proof"
  bash "$here/$proof/verify_all.sh" || exit 1
done
echo "All programs of both proofs passed."
