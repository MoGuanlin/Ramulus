module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelTraversedFaces
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped unitInterval

theorem sum_succ_sub_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm _ (f 0),
    ← Fin.sum_univ_succ, Fin.sum_univ_castSucc, add_comm]

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
