module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith

public section

namespace DelaunayDirect.MediumAngles

open Real Set

theorem neg_cos_bounds_of_offset {v : ℝ} (hl : 0.303 < v - π / 2) (hu : v - π / 2 < 0.304) :
    -cos v ∈ Ioo 0.298 0.304 := by
  have hp : 0 < v - π / 2 := by linarith
  rw [← sin_sub_pi_div_two]
  exact ⟨by linarith [sin_gt_sub_cube hp, pow_le_pow_left₀ hp.le hu.le 3],
    (sin_le hp.le).trans_lt hu⟩

theorem cos_drop_obtuse {u v z : ℝ} (hl : π / 2 ≤ u) (huv : u ≤ v) (hu : v ≤ z) (hz : z ≤ π) :
    sin z * (v - u) ≤ cos u - cos v := by
  have h := (convex_Icc (π / 2) z).image_sub_le_mul_sub_of_deriv_le
    continuous_cos.continuousOn differentiable_cos.differentiableOn (C := -sin z) (by
      intro w hw
      obtain ⟨hw₁, hw₂⟩ := interior_subset hw
      rw [Real.deriv_cos, neg_le_neg_iff, ← cos_sub_pi_div_two, ← cos_sub_pi_div_two w]
      exact cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hw₁)
        ((sub_le_self _ pi_div_two_pos.le).trans hz) (sub_le_sub_right hw₂ _))
    u ⟨hl, huv.trans hu⟩ v ⟨hl.trans huv, hu⟩ huv
  linarith only [h]

end DelaunayDirect.MediumAngles
