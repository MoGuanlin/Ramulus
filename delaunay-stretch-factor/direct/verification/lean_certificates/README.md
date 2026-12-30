# Lean 4 Companion Numerical Verifiers (Direct Proof)

These scripts verify the finite-dimensional interval-arithmetic bounds isolated in `../../lean/DelaunayDirect/NumericInterface.lean`, `../../lean/DelaunayDirect/Main.lean` (`DirectNumericCert`), and the module-level `NumericAux.lean` files (~72 s total).

The programs for Section 8 of `../../proof_direct.pdf` are in [`../paper/`](../paper/README.md).

| Folder | Scripts | Lean certificate target | Time | Dependencies |
|---|---|---|---|---|
| `matching_root/` | `verify.py` | `MatchingRootBounds`, `MatchAngleBounds`, `SumBounds` | ~5 s | `python-flint` |
| `profile_continuation/` | `profile.py`, `scalar.py`, `faces.py` | `ProfileBounds`, `OutsideSign`, strip gap | ~20 s | `python-flint` |
| `strip_certification/` | `strip.py` | `TightSign`, `EndRegionBounds` | ~8 s | `python-flint` |
| `price_bridge/` | `verify.py`, `verify.cpp`, `interval.h`, `profile.h`, `base.h`, `delay.h` | `PriceBridgeCert`, `SignChangeBounds` | ~37 s | `g++` (C++17) + Python 3 stdlib |

## Running the scripts

```bash
(cd matching_root && python3 -B verify.py)
(cd profile_continuation && python3 -B profile.py && python3 -B scalar.py && python3 -B faces.py)
(cd strip_certification && python3 -B strip.py)
(cd price_bridge && python3 -B verify.py)
```
