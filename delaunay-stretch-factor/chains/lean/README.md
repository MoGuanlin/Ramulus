# `DelaunayChains` — Lean 4 Formalization (Chains of Disks)

- **Toolchain:** `leanprover/lean4:v4.37.1` with Mathlib `v4.37.1`
- **Entry point:** `DelaunayChains/Main.lean` exporting:
  - `DelaunayChains.exact_delaunay_stretch`
  - `DelaunayChains.delaunay_int_gp_certificate`
  - `DelaunayChains.delaunay_stretch_maximum`
  - `DelaunayChains.delaunay_stretch_shooting_iff`

## Build and audit

```bash
lake exe cache get
lake --log-level=error build
python3 scripts/audit_lean.py --strict-final
```
