# The exact stretch factor of planar Delaunay triangulations: proof through chains of disks

The stretch factor of planar Delaunay triangulations is U\* = 1.5934986..., the first coordinate of the solution of a system of five equations. This folder contains a proof of this result.

| Part | Content |
|---|---|
| `proof_chains.pdf` | The proof. The exact value is Theorem 1.1 |
| `lean/` | Theorem 1.1 in Lean 4, with numerical hypotheses |
| `verification/` | The programs that prove these hypotheses and verify the numerical steps of `proof_chains.pdf`, with the files that they read |

## The Lean theorem

The theorem `DelaunayStretch.exact_delaunay_stretch` in `lean/DelaunayStretch/Main.lean` states that the stretch factor is U\* and lies between 1.59349860184618 and 1.59349860184619. Its 56 hypotheses are the propositions in the structures `ODERootData`, `LowerNumericCertificate` and `UpperNumericCertificate`. They describe the solution of the five equations and state numerical inequalities for it. Lean does not prove them. The program `verification/lean_hypotheses.py` proves all 56 as they are stated in Lean, with interval arithmetic. The Lean theorem and this program together prove Theorem 1.1.

The file `lean/lean-toolchain` names the version of Lean. The following commands check the theorem. The second command downloads the compiled library Mathlib.

```
cd lean
lake exe cache get
lake build
```

The program reads the finite subdivisions in the hypotheses from the files in `lean/`. Where a derivative of f occurs in the hypotheses, it uses f′ = −F_x, which Lean proves in `SolvesAt.hasDerivAt_f`. In `poly_box_check` and `line_box_check`, where Lean leaves the choice of the numbers a and b open, it takes a = v and b = c.

## The programs

The programs need Python 3.11 or later, python-flint 0.8.0 and SymPy 1.12. Two of the stored results record the versions of these packages, so other versions can lead to a mismatch. The script `verify_all.sh` runs all 8 programs, which takes about two minutes. It prints one line for each program and stops at the first program that fails.

```
python3 -m pip install -r verification/requirements.txt
bash verify_all.sh
```

| Program in `verification/` | What it verifies |
|---|---|
| `lean_hypotheses.py` | The hypotheses of the Lean theorem |
| `equations/replay.py` | Sections 4.2 to 4.5 of `proof_chains.pdf` |
| `equations/symbolic_checks.py` | Section 4.6 |
| `chains/section05/certify_geometry.py --replay` | Section 5.2 |
| `chains/section06/certify_terminal.py --replay` | Section 6.5 |
| `chains/section06/symbolic_checks.py --replay` | Section 6.6 |
| `chains/section07/certify.py` | Section 7.3 |
| `chains/section12/certify.py` | Sections 12.3 to 12.6 |

A program that passes all its tests prints a line that begins with `PASS`. Some of the tests are Python assertions, so do not run the programs with the option `-O`.
