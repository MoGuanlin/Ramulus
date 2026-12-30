import DelaunayDirect.EndRegions.MassSigns
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

def Q (M : MatchingRootBounds) (q : ℝ) := 1 + M.C_circ * cos q
def Fc (M : MatchingRootBounds) := arccos (-1 / M.C_circ)

lemma Q_antitone (M : MatchingRootBounds) : AntitoneOn (Q M) (Icc 0 π) := by
  intro x hx y hy h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 h) (C_pos M).le)

lemma C_cos_Fc (M : MatchingRootBounds) : M.C_circ * cos (Fc M) = -1 := by
  have hl : -1 ≤ -1 / M.C_circ := (le_div_iff₀ (C_pos M)).2 (by linarith [(C_bounds M).1])
  have hu : -1 / M.C_circ ≤ 1 := (div_le_iff₀ (C_pos M)).2 (by linarith [C_pos M])
  rw [Fc, cos_arccos hl hu, mul_div_cancel₀ _ (C_pos M).ne']

lemma Q_Fc (M : MatchingRootBounds) : Q M (Fc M) = 0 := by rw [Q, C_cos_Fc, add_neg_cancel]

lemma Fc_mem (M : MatchingRootBounds) : Fc M ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x a q : ℝ}

include P in
lemma Q_neg_on_tail (hq : q ∈ Icc (F M) (π + bCap)) : Q M q < 0 := by
  unfold Q
  linarith [tail_cos_bound P hq]

include P in
lemma lt_Fc_of_Q_pos (hq : q ∈ Icc 0 (π + bCap)) (h : 0 < Q M q) : q < Fc M := by
  have hf : q < F M := lt_of_not_ge fun he => h.not_ge (Q_neg_on_tail P ⟨he, hq.2⟩).le
  by_contra! he
  exact h.not_ge ((Q_antitone M (Fc_mem M) ⟨hq.1, (hf.trans (cuts M).2.2).le⟩ he).trans_eq
    (Q_Fc M))

lemma Q_R_bounds : 0 < Q M P.R_zero ∧ Q M P.R_zero < 0.527 := by
  have hs := sin_lt (sub_pos.mpr (half_pi_lt_R P))
  have hl := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos] : -(π / 2) ≤ 0.303)
    (show P.R_zero - π / 2 ≤ π / 2 by linarith [P.hR_bounds, pi_gt_d4])
    (by linarith [P.hR_bounds, pi_lt_d4])
  rw [sin_sub_pi_div_two] at hl hs
  have h₁ : -0.304 < cos P.R_zero := by linarith [P.hR_bounds, pi_gt_d4]
  have h₂ : cos P.R_zero < -0.298 := by
    linarith [sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.303)]
  unfold Q
  exact ⟨by linarith [mul_lt_mul_of_pos_left h₁ (C_pos M), (C_bounds M).2],
    by linarith [mul_lt_mul_of_pos_left h₂ (C_pos M), (C_bounds M).1]⟩

lemma Fc_bounds : P.R_zero < Fc M ∧ Fc M < F M := by
  have hb : π ≤ π + bCap := le_add_of_nonneg_right (by unfold bCap; norm_num)
  have hf := (cuts M).2.2.le
  have hr := pi_div_two_pos.trans (half_pi_lt_R P)
  refine ⟨lt_Fc_of_Q_pos P ⟨hr.le, (R_lt_F P).le.trans (hf.trans hb)⟩ (Q_R_bounds P).1, ?_⟩
  by_contra! h
  have hm := Q_antitone M ⟨(hr.trans (R_lt_F P)).le, hf⟩ (Fc_mem M) h
  exact (Q_neg_on_tail P ⟨le_rfl, hf.trans hb⟩).not_ge ((Q_Fc M).ge.trans hm)

lemma C_sin_Fc_gt (M : MatchingRootBounds) : 1.23 < M.C_circ * sin (Fc M) := by
  have hs := mul_nonneg (C_pos M).le (sin_nonneg_of_nonneg_of_le_pi
    (Fc_mem M).1 (Fc_mem M).2)
  have he : (M.C_circ * sin (Fc M)) ^ 2 = M.C_circ ^ 2 - 1 := by
    rw [mul_pow, sin_sq, mul_sub, mul_one, ← mul_pow, C_cos_Fc]
    ring
  nlinarith [(C_bounds M).1]

lemma Fc_slope :
    1 / (F M - P.R_zero) < M.C_circ * sin (Fc M) / Q M P.R_zero := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (R_lt_F P)) (Q_R_bounds P).1).2
  nlinarith [C_sin_Fc_gt M, quad_width P, (Q_R_bounds P).2]

private lemma Q_drop (hx : P.R_zero ≤ x) (ha : 0 ≤ a) (hf : x + a ≤ Fc M) :
    M.C_circ * sin (Fc M) * (x - P.R_zero) ≤ Q M (P.R_zero + a) - Q M (x + a) := by
  have hs (y : ℝ) (hy : y ∈ Icc (P.R_zero + a) (x + a)) : sin (Fc M) ≤ sin y := by
    rw [← sin_pi_sub (Fc M), ← sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos, (Fc_mem M).2]) (by linarith [hy.1, half_pi_lt_R P])
      (by linarith [hy.2])
  have hi : (∫ _ in P.R_zero + a..x + a, sin (Fc M)) ≤
      ∫ y in P.R_zero + a..x + a, sin y :=
    intervalIntegral.integral_mono_on (add_le_add hx le_rfl)
      (continuous_const.intervalIntegrable _ _) (continuous_sin.intervalIntegrable _ _) hs
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_sin] at hi
  unfold Q
  linarith [mul_le_mul_of_nonneg_left hi (C_pos M).le]

lemma chord_le_B_ratio (hx : x ∈ Icc P.R_zero (F M)) :
    1 - (x - P.R_zero) / (F M - P.R_zero) ≤ B P x / P.V_ext P.R_zero := by
  have hv : 0 < P.V_ext P.R_zero := by linarith [P.hVR_bounds]
  have hw := sub_pos.mpr (R_lt_F P)
  have hl := div_nonneg (sub_nonneg.mpr hx.1) hw.le
  have hu : (x - P.R_zero) / (F M - P.R_zero) ≤ 1 :=
    (div_le_one hw).2 (sub_le_sub hx.2 le_rfl)
  rw [B_quad P hx, quad, mul_div_cancel_left₀ _ hv.ne', ← div_pow]
  exact sub_le_sub le_rfl (by nlinarith)

lemma Q_ratio_le_B_ratio (hx : x ∈ Icc P.R_zero π) (ha : a ∈ Ioc 0 bCap)
    (h : 0 < Q M (x + a)) :
    0 < Q M (P.R_zero + a) ∧
      Q M (x + a) / Q M (P.R_zero + a) ≤ B P x / P.V_ext P.R_zero := by
  have hr := (pi_div_two_pos.trans (half_pi_lt_R P)).le
  have hra := le_add_of_nonneg_right ha.1.le (a := P.R_zero)
  have hxa := add_le_add hx.1 (le_refl a)
  have hf := lt_Fc_of_Q_pos P ⟨(hr.trans hra).trans hxa, add_le_add hx.2 ha.2⟩ h
  have hπ := hf.le.trans (Fc_mem M).2
  have hm : P.R_zero + a ∈ Icc 0 π := ⟨hr.trans hra, hxa.trans hπ⟩
  have hp := h.trans_le (Q_antitone M hm ⟨hm.1.trans hxa, hπ⟩ hxa)
  have hu := Q_antitone M ⟨hr, hx.1.trans hx.2⟩ hm hra
  have hdx := sub_nonneg.mpr hx.1
  have hs := mul_le_mul_of_nonneg_right (Fc_slope P).le hdx
  rw [div_mul_eq_mul_div, one_mul] at hs
  refine ⟨hp, ?_⟩
  calc
    _ ≤ 1 - M.C_circ * sin (Fc M) / Q M (P.R_zero + a) * (x - P.R_zero) := by
      rw [div_mul_eq_mul_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hp, one_mul]
      linarith [Q_drop P hx.1 ha.1.le hf.le]
    _ ≤ 1 - M.C_circ * sin (Fc M) / Q M P.R_zero * (x - P.R_zero) :=
      sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by linarith [C_sin_Fc_gt M]) hp hu) hdx)
    _ ≤ 1 - (x - P.R_zero) / (F M - P.R_zero) := sub_le_sub le_rfl hs
    _ ≤ _ := chord_le_B_ratio P ⟨hx.1, by linarith [ha.1, (Fc_bounds P).2]⟩

end DelaunayDirect.EndRegions
