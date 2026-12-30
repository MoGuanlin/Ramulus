# The exact stretch factor of planar Delaunay triangulations: direct proof

The worst-case stretch factor of planar Delaunay triangulations is $C_\circ = 1.59349860184618149762\ldots$. This folder contains a self-contained proof establishing $C_D = C_D^{\mathrm{gp}} = C_\circ$ directly on planar Delaunay triangulations, without passing through chains of disks.

| Part | Content |
|---|---|
| [`proof_direct.pdf`](proof_direct.pdf) | 50-page standalone proof. The exact value is Theorem 1.1 |
| [`lean/`](lean/README.md) | A Lean 4 formalization without `sorry`. It uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound` |
| [`verification/`](verification/README.md) | Interval-arithmetic verifiers for Section 8 of the paper (`verification/paper/`) and for the Lean 4 certificate interfaces (`verification/lean_certificates/`) |

## Running the numerical verifiers

Requires Python 3.11 or later, `python-flint` (Arb ball arithmetic), and `g++` with C++17 support (for `verification/lean_certificates/price_bridge/`).

```bash
python3 -m pip install -r ../requirements.txt
bash verify_all.sh
```

To run only one suite, pass `--paper-only` (~4 min on 4 cores) or `--lean-only` (~72 s).

## Checking the Lean 4 theorem

The main theorem is `DelaunayDirect.exact_direct_delaunay_stretch` in `lean/DelaunayDirect/Main.lean`.

```bash
cd lean
lake exe cache get
lake --log-level=error build
python3 scripts/audit_lean.py --strict-final
```
