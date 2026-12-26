# Proofs of the exact stretch factor of planar Delaunay triangulations

Supplementary material to the paper *Ramulus: A Multi-Agent System for Sustained Research, from First Idea to Closure* by Guanlin Mo, Kangke Cheng and Hu Ding.

The stretch factor of planar Delaunay triangulations is U\* = 1.5934986..., the first coordinate of the solution of a system of five equations. This folder contains two proofs of this result and the programs that verify their numerical steps.

| Folder | Content |
|---|---|
| `proofs/` | The proof through chains of disks, `proof_chains.pdf` (101 pages), and the direct proof, `proof_direct.pdf` (115 pages), with their LaTeX sources |
| `verification/` | The programs and the files that they read |
| `problems/` | The statements of the problems: `problem_chains.md` and `problem_earlier.md` for the proof through chains of disks, `problem_direct.md` for the direct proof, and `references.md` listing the published references provided to the campaigns |

In both documents the exact value is Theorem 1.1. Theorem 1.2 of `proof_direct.pdf` shows that no finite point set attains it.

## Running the programs

The programs need Python 3.11 or later, python-flint 0.8.0 and SymPy 1.12. Two of the stored results record the versions of these packages, so other versions can lead to a mismatch.

```
cd verification
python3 -m pip install -r requirements.txt
```

The script `verify_all.sh` in this folder runs all 14 programs, which takes a few minutes. It prints one line for each program and stops at the first program that fails.

```
cd ..
./verify_all.sh
```

The following commands run the same programs one by one, starting in the folder `verification`. The folders `chains` and `direct` belong to `proof_chains.pdf` and `proof_direct.pdf`, and each comment names the section that uses the program.

```
cd equations                                               # used in both documents
python3 -B replay.py                                       # chains: Sections 4.2 to 4.5, direct: Sections 2.2 to 2.5
python3 -B symbolic_checks.py                              # chains: Section 4.6, direct: Section 2.6

cd ../chains
python3 -B section05/certify_geometry.py --replay          # Section 5.2
python3 -B section06/certify_terminal.py --replay          # Section 6.5
python3 -B section06/symbolic_checks.py --replay           # Section 6.6
python3 -B section07/certify.py                            # Section 7.3
python3 -B section12/certify.py                            # Sections 12.3 to 12.6

cd ../direct
python3 -B section03/certify_window.py                     # Section 3.2
python3 -B section05/verify.py                             # Section 5.4
python3 -B section06/verify.py                             # Section 6.6
python3 -B section07/verify.py                             # Section 7.5
python3 -B section14/certify_continuation.py               # Section 14.7
python3 -B section14/certify_support.py                    # Section 14.7
python3 -B section15/verify.py                             # Section 15.7
```

The program `replay.py` runs `certify_coupled_contact.py`, `certify_price_branch.py`, `uniform_core.py` and `certify_core_cap.py` and compares their results with the stored ones.

A program that passes all its tests prints a line that begins with `PASS`, and it stops with an error at the first test that fails. Some of the tests are Python assertions, so do not run the programs with the option `-O`. The programs verify the numerical steps only, and the documents contain the rest of the proofs.
