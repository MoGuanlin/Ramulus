# The exact stretch factor of planar Delaunay triangulations: direct proof

The stretch factor of planar Delaunay triangulations is U\* = 1.5934986..., the first coordinate of the solution of a system of five equations. No finite point set attains it. This folder contains a proof of these results.

| Part | Content |
|---|---|
| `proof_direct.pdf` | The proof. The exact value is Theorem 1.1, and Theorem 1.2 shows that no finite set attains it |
| `lean/` | These results in Lean 4, with numerical hypotheses and without the explicit bound in Theorem 1.2 |
| `verification/` | The programs that prove these hypotheses and verify the numerical steps of `proof_direct.pdf`, with the files that they read |

## The Lean theorem

The theorem `DelaunayDirect.exact_direct_delaunay_stretch` in `lean/DelaunayDirect/Main.lean` states that the stretch factor is U\*, also for point sets in general position, that it lies between 1.59349860184618 and 1.59349860184619, and that every Delaunay triangulation of a finite set has a stretch factor smaller than U\*. The explicit bound in Theorem 1.2 is not part of the Lean theorem. The 67 hypotheses of the Lean theorem are the propositions in the structures `ODERootData`, `InitialNumericCert`, `DirectLowerNumericCert` and `DirectUpperNumericCert`. They describe the solution of the five equations and the polynomials of Section 7, and state numerical inequalities for them. Lean does not prove them. The program `verification/lean_hypotheses.py` proves all 67 as they are stated in Lean, with exact rational arithmetic and interval arithmetic. The Lean theorem and this program together prove Theorem 1.1 and that no finite set attains U\*.

The file `lean/lean-toolchain` names the version of Lean. The following commands check the theorem. The second command downloads the compiled library Mathlib.

```
cd lean
lake exe cache get
lake build
```

The program reads the finite subdivisions in the hypotheses from the files in `lean/`, and the coefficients of the polynomials from `verification/direct/section07/coefficients.txt`.

## The programs

The programs need Python 3.11 or later, python-flint 0.8.0 and SymPy 1.12. The script `verify_all.sh` runs all 10 programs, which takes about two minutes. It prints one line for each program and stops at the first program that fails.

```
python3 -m pip install -r verification/requirements.txt
bash verify_all.sh
```

| Program in `verification/` | What it verifies |
|---|---|
| `lean_hypotheses.py` | The hypotheses of the Lean theorem |
| `equations/replay.py` | Sections 2.2 to 2.5 of `proof_direct.pdf` |
| `equations/symbolic_checks.py` | Section 2.6 |
| `direct/section03/certify_window.py` | Section 3.2 |
| `direct/section05/verify.py` | Section 5.4 |
| `direct/section06/verify.py` | Section 6.6 |
| `direct/section07/verify.py` | Section 7.5 |
| `direct/section14/certify_continuation.py` | Section 14.7 |
| `direct/section14/certify_support.py` | Section 14.7 |
| `direct/section15/verify.py` | Section 15.7 |

A program that passes all its tests prints a line that begins with `PASS`. Some of the tests are Python assertions, so do not run the programs with the option `-O`.
