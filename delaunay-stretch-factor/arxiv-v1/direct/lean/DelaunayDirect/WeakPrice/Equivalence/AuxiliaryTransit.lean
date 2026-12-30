module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySeparator
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set AffineMap

namespace TerminalRefinement

variable {n : ℕ} {θ : Fin (n + 1) → ℝ}

theorem convex_polygonHull (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) :
    Convex ℝ (polygonHull c ρ θ) :=
  convex_convexHull ℝ _

theorem chord_subset_polygonHull (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    segment ℝ (circleMap c ρ (θ i)) (circleMap c ρ (θ j)) ⊆ polygonHull c ρ θ :=
  (convex_polygonHull c ρ θ).segment_subset (vertex_mem_polygonHull c ρ θ i)
    (vertex_mem_polygonHull c ρ θ j)

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

theorem ofReal_image_Icc_eq_segment {u v : ℝ} (h : u ≤ v) :
    Complex.ofReal '' Icc u v = segment ℝ (u : ℂ) (v : ℂ) := by
  rw [← segment_eq_Icc h]
  exact image_segment ℝ Complex.ofRealLI.toLinearMap.toAffineMap u v

theorem ofReal_image_Ioo_eq_openSegment {u v : ℝ} (h : u < v) :
    Complex.ofReal '' Ioo u v = openSegment ℝ (u : ℂ) (v : ℂ) := by
  rw [← openSegment_eq_Ioo h]
  exact image_openSegment ℝ Complex.ofRealLI.toLinearMap.toAffineMap u v

end SaturatedPrice

end DelaunayDirect
