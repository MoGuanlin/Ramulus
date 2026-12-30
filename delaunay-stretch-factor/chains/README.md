# The exact stretch factor of planar Delaunay triangulations: proof through chains of disks

The worst-case stretch factor of planar Delaunay triangulations is $C = 1.59349860184618149762\ldots$, defined by a four-equation shooting system on a profile ODE. This folder contains a self-contained proof through chains of disks showing $C_D = C_D^{\mathrm{gp}} = C_D^{\mathrm{int,gp}} = C$, including general-position finite realizations with integer coordinates.

| Part | Content |
|---|---|
| [`proof_chains.pdf`](proof_chains.pdf) | 56-page standalone proof. The exact value and integer-coordinate realization are Theorem 1.1 |
| [`lean/`](lean/README.md) | A Lean 4 formalization without `sorry`. It uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound` |
| [`verification/`](verification/README.md) | Interval-arithmetic and exact-arithmetic verification programs for Appendix A, Section 12, and the Lean certificate interfaces |

## Running the numerical verifiers

Requires Python 3.11 or later and `python-flint` (Arb ball arithmetic). The lower-bound and tolerance scripts use only the Python standard library.

```bash
python3 -m pip install -r ../requirements.txt
bash verify_all.sh
```

## Checking the Lean 4 theorem

The main theorem is `DelaunayChains.exact_delaunay_stretch` in `lean/DelaunayChains/Main.lean`.

```bash
cd lean
lake exe cache get
lake --log-level=error build
python3 scripts/audit_lean.py --strict-final
```
