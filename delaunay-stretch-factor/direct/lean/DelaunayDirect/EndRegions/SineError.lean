import DelaunayDirect.DirectModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {θ : ℝ}

def sineErrorRatio (θ : ℝ) := (θ - sin θ) / (1 - cos θ)

lemma one_sub_cos_pos (hθ : θ ∈ Ioc 0 π) : 0 < 1 - cos θ := by
  apply sub_pos.mpr
  simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2 hθ.1

lemma sineErrorRatio_deriv (hθ : θ ∈ Ioc 0 π) :
    HasDerivAt sineErrorRatio ((2 * (1 - cos θ) - θ * sin θ) / (1 - cos θ) ^ 2) θ := by
  refine (((hasDerivAt_id' θ).fun_sub (hasDerivAt_sin θ)).fun_div
    ((hasDerivAt_cos θ).const_sub 1) (one_sub_cos_pos hθ).ne').congr_deriv ?_
  congr 1
  linear_combination sin_sq_add_cos_sq θ

lemma sineErrorRatio_num_nonneg (hθ : θ ∈ Ioo 0 π) :
    0 ≤ 2 * (1 - cos θ) - θ * sin θ := by
  have hp := half_pos hθ.1
  have hu := div_lt_div_of_pos_right hθ.2 zero_lt_two
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hp, hu⟩
  have hs := sin_pos_of_pos_of_lt_pi hp ((half_lt_self hθ.1).trans hθ.2)
  have ht := le_tan hp.le hu
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
  have hs₂ := sin_two_mul (θ / 2)
  have hc₂ := cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hs₂ hc₂
  rw [hs₂, hc₂]
  linear_combination 4 * mul_le_mul_of_nonneg_left ht hs.le

theorem sineErrorRatio_monotoneOn : MonotoneOn sineErrorRatio (Ioc 0 π) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    (fun _ hx => (sineErrorRatio_deriv hx).continuousAt.continuousWithinAt)
    (fun _ hx => (sineErrorRatio_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
    ?_
  intro x hx
  rw [(sineErrorRatio_deriv (interior_subset hx)).deriv]
  rw [interior_Ioc] at hx
  exact div_nonneg (sineErrorRatio_num_nonneg hx) (sq_nonneg _)

lemma sineErrorRatio_pi : sineErrorRatio π = P_pi2 := by
  norm_num [sineErrorRatio, P_pi2, sin_pi, cos_pi]

lemma abs_sub_sin_le_of_mem_Icc (hθ : θ ∈ Icc 0 π) :
    |θ - sin θ| ≤ P_pi2 * (1 - cos θ) := by
  rcases hθ.1.eq_or_lt with h | h
  · simp [← h]
  have hx : θ ∈ Ioc 0 π := ⟨h, hθ.2⟩
  have hm := sineErrorRatio_monotoneOn hx ⟨pi_pos, le_rfl⟩ hθ.2
  rw [abs_of_nonneg (sub_nonneg.mpr (sin_le h.le))]
  exact (div_le_iff₀ (one_sub_cos_pos hx)).mp (hm.trans_eq sineErrorRatio_pi)

theorem abs_sub_sin_le_mul_one_sub_cos (hθ : |θ| ≤ π) :
    |θ - sin θ| ≤ P_pi2 * (1 - cos θ) := by
  rcases le_total 0 θ with h | h
  · exact abs_sub_sin_le_of_mem_Icc ⟨h, (le_abs_self _).trans hθ⟩
  have hn := abs_sub_sin_le_of_mem_Icc ⟨neg_nonneg.mpr h, (neg_le_abs _).trans hθ⟩
  rwa [sin_neg, cos_neg, neg_sub_neg, abs_sub_comm] at hn

end DelaunayDirect.EndRegions
