# Numerical Verification Programs (Chains of Disks)

These scripts verify every interval-arithmetic computation cited in Appendix A and Section 12 of `../proof_chains.pdf`, as well as the numerical certificate interfaces of `../lean/` (`DelaunayChains/NumericInterface.lean` and `DelaunayChains/FigureMesh/NumericAux.lean`).

| Folder | Files | Proof reference | Dependencies |
|---|---|---|---|
| `upper_bound/` | `shooting.py`, `verify.py` | Appendix A.1–A.3 (Theorem 2.3, Lemmas 2.4, 7.1, 7.7, 8.3, 8.4) | `python-flint` |
| `lower_bound/` | `verify.py`, `witness.py` | Appendix A.4–A.5 (Lemmas 9.5, 11.1) | Python 3 stdlib |
| `integer_tolerance/` | `tolerance.py` | Theorem 1.1 / Section 12 (explicit integer-coordinate tolerance threshold) | Python 3 stdlib |

## Running the scripts

```bash
(cd upper_bound && python3 -B verify.py)
(cd lower_bound && python3 -B verify.py)
(cd integer_tolerance && python3 -B tolerance.py 1/1000 --threshold-only)
```
