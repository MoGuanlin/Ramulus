import DelaunayDirect.EndRegions.CutTrialGain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace DelaunayDirect.EndRegions.Cut

open Real Set

variable {M : MatchingRootBounds} {φ x x₁ x₂ : ℝ}

lemma outer_weight (hφ : φ ∈ Ico 0 (T M)) :
    -sin (φ - T M) ∈ Ioc 0 (sin (T M)) := by
  have ht := (T_bounds M).2.trans bCap_lt_half_pi
  have hp := sub_pos.mpr hφ.2
  have hu := sub_le_self (T M) hφ.1
  rw [← sin_neg, neg_sub]
  exact ⟨sin_pos_on_cap ⟨hp, hu.trans (T_mem_cap M).2⟩,
    sin_le_sin_of_le_of_le_pi_div_two ((neg_nonpos.mpr pi_div_two_pos.le).trans hp.le) ht.le hu⟩

lemma outer_weights (hφ : φ ∈ Ico 0 (T M)) :
    -sin (φ - T M) ≤ sin (φ + T M) ∧ (0 < φ → -sin (φ - T M) < sin (φ + T M)) := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (T_mem_cap M))
  have hu := hφ.2.le.trans (T_mem_cap M).2
  have hs := sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans (lowerAngle_mem_pi (T_mem_lower M)).2).le
  rw [sin_sub, sin_add]
  refine ⟨by linarith only [mul_nonneg hs hc.le], fun hp => ?_⟩
  linarith only [mul_pos (sin_pos_on_cap ⟨hp, hu⟩) hc]

lemma cot_T_bounds (M : MatchingRootBounds) : cot (T M) ∈ Ioo 0 1 := by
  have ht := T_mem_cap M
  have hs := sin_pos_on_cap ht
  have h := cos_lt_cos_of_nonneg_of_le_pi
    (sub_nonneg.mpr (ht.2.trans bCap_lt_half_pi.le)) (lowerAngle_mem_pi (T_mem_lower M)).2.le
    (show π / 2 - T M < T M by linarith only [(T_bounds M).1])
  rw [cos_pi_div_two_sub] at h
  rw [cot_eq_cos_div_sin]
  exact ⟨div_pos (cos_pos_on_cap (Ioc_subset_Icc_self ht)) hs, (div_lt_one hs).mpr h⟩

theorem shifted_sin_ratio (hφ : φ ∈ Ico 0 (T M)) (hx : x ∈ Ioc 0 (F M)) :
    sin (x - φ) / sin x < 2 := by
  have hf := (cuts M).2.2
  have hxπ := hx.2.trans_lt hf
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hxπ
  have hc : -cot (T M) ≤ cot x := by
    have h := cot_antitone ⟨hx.1, hxπ⟩ ⟨hx.1.trans_le hx.2, hf⟩ hx.2
    simpa only [F, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div] using h
  have hp := sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans (lowerAngle_mem_pi (T_mem_lower M)).2).le
  have ht := cot_T_bounds M
  calc
    _ = cos φ - cot x * sin φ := by
      rw [sin_sub, cot_eq_cos_div_sin]
      field_simp
    _ ≤ cos φ + cot (T M) * sin φ := by
      linarith only [mul_le_mul_of_nonneg_right hc hp]
    _ < 2 := by
      linarith only [cos_le_one φ, (mul_le_of_le_one_right ht.1.le (sin_le_one φ)).trans_lt ht.2]

theorem shifted_integral_lt (hφ : φ ∈ Ico 0 (T M)) (hl : φ ≤ x₂) (hu : x₁ ≤ F M)
    (h : x₂ < x₁) :
    sin (T M) * (∫ x in x₂..x₁, sin (x - φ)) <
      2 * sin (T M) * (∫ x in x₂..x₁, sin x) := by
  have hlt (x : ℝ) (hx : x ∈ Ioc x₂ x₁) : sin (x - φ) < 2 * sin x := by
    have hx' : x ∈ Ioc 0 (F M) := ⟨(hφ.1.trans hl).trans_lt hx.1, hx.2.trans hu⟩
    exact (div_lt_iff₀ (sin_pos_of_pos_of_lt_pi hx'.1 (hx'.2.trans_lt (cuts M).2.2))).mp
      (shifted_sin_ratio hφ hx')
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun x => sin (x - φ)) (g := fun x => 2 * sin x) h (by fun_prop) (by fun_prop)
    (fun x hx => (hlt x hx).le) ⟨x₁, right_mem_Icc.mpr h.le, hlt _ (right_mem_Ioc.mpr h)⟩
  rw [intervalIntegral.integral_const_mul] at hi
  rw [mul_comm 2, mul_assoc]
  exact mul_lt_mul_of_pos_left hi (sin_pos_on_cap (T_mem_cap M))

theorem shifted_cos_drop_lt (hφ : φ ∈ Ico 0 (T M)) (hl : φ ≤ x₂) (hu : x₁ ≤ F M)
    (h : x₂ < x₁) :
    sin (T M) * (cos (x₂ - φ) - cos (x₁ - φ)) <
      2 * sin (T M) * (cos x₂ - cos x₁) := by
  simpa only [intervalIntegral.integral_comp_sub_right sin, integral_sin] using
    shifted_integral_lt hφ hl hu h

end DelaunayDirect.EndRegions.Cut
