import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

variable {z t t' d d' a b : ℝ}

lemma label_div_sin_mem_iff (hs : 0 < sin t) :
    d / sin t ∈ Icc (-1) 1 ↔ |d| ≤ sin t := by
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hs, div_le_one hs]

lemma abs_label_mul_sin (hz : z ∈ Icc (-1) 1) (hs : 0 ≤ sin t) :
    |z * sin t| ≤ sin t := by
  rw [abs_mul, abs_of_nonneg hs]
  exact mul_le_of_le_one_left hs (abs_le.mpr hz)

lemma abs_label_interpolation (ht : t ∈ Icc 0 π) (ht' : t' ∈ Icc 0 π)
    (hd : |d| ≤ sin t) (hd' : |d'| ≤ sin t') (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |a * d + b * d'| ≤ sin (a * t + b * t') := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hd ha) (mul_le_mul_of_nonneg_left hd' hb)).trans
    (strictConcaveOn_sin_Icc.concaveOn.2 ht ht' ha hb hab)

end DelaunayDirect.EndRegions
