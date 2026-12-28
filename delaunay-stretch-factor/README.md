# The exact stretch factor of planar Delaunay triangulations

Supplementary material to the paper *Ramulus: A Multi-Agent System for Sustained Research, from First Idea to Closure* by Guanlin Mo, Kangke Cheng and Hu Ding.

The worst-case stretch factor of planar Delaunay triangulations is U\* = 1.5934986..., the first coordinate of the solution of a system of five equations. This folder contains two proofs of this result.

| Folder | Proof | Document |
|---|---|---|
| `chains/` | Through chains of disks | `proof_chains.pdf`, 101 pages |
| `direct/` | Directly on the triangulations, without chains of disks. It also shows that no finite point set attains U\* | `proof_direct.pdf`, 115 pages |

## What each folder contains

The two folders have the same three parts.

- **The document.** It contains the whole proof. The exact value is Theorem 1.1 in both documents.
- **The verification programs**, in `verification/`. Some steps of the proof are inequalities between explicit numbers and functions. The programs verify these steps with interval arithmetic and exact arithmetic.
- **The Lean formalization**, in `lean/`. It states and proves the main theorem in Lean 4. The Lean theorem has a finite list of numerical hypotheses, 56 in `chains/` and 67 in `direct/`. Lean does not prove them. The program `verification/lean_hypotheses.py` proves all of them, as they are stated in Lean, with interval arithmetic. The Lean theorem and this program together prove the main theorem.

The README of each folder states the Lean theorem and lists the programs with the sections of the document that use them.

## Running the programs

The programs need Python 3.11 or later, python-flint 0.8.0 and SymPy 1.12.

```
python3 -m pip install -r requirements.txt
bash verify_all.sh
```

The script runs the 8 programs of `chains/` and the 10 programs of `direct/`, which takes about four minutes. It prints one line for each program and stops at the first program that fails. The scripts `chains/verify_all.sh` and `direct/verify_all.sh` run the programs of one proof.

## Checking the Lean theorems

The file `lean-toolchain` in each of the two Lean projects names the version of Lean. The second command downloads the compiled library Mathlib.

```
cd chains/lean
lake exe cache get
lake build
```

The same commands in `direct/lean` check the theorem of the direct proof.
