# `DelaunayDirect` — Lean 4 Formalization (Direct Proof)

- **Toolchain:** `leanprover/lean4:v4.37.1` with Mathlib `v4.37.1`
- **Entry point:** `DelaunayDirect/Main.lean` exporting:
  - `DelaunayDirect.exact_direct_delaunay_stretch`
  - `DelaunayDirect.direct_delaunay_upper_bound`
  - `DelaunayDirect.direct_delaunay_lower_witnesses`
  - `DelaunayDirect.direct_delaunay_gp_witnesses`
  - `DelaunayDirect.direct_delaunay_rational_gp_witnesses`

## Build and audit

```bash
lake exe cache get
lake --log-level=error build
python3 scripts/audit_lean.py --strict-final
```
