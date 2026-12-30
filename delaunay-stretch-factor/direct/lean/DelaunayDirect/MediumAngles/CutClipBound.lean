import DelaunayDirect.MediumAngles.CutCandidate

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} {A r φ u ρ η h : ℝ}

private theorem a_lt_T (M : MatchingRootBounds) : M.a0 < T M := by
  linarith only [two_a_lt M, T_add_a M]

private theorem a_lt_pi (M : MatchingRootBounds) : M.a0 < π :=
  (a_lt_T M).trans ((T_lt_F M).trans_le (F_mem M).2)

private theorem cut_sin_pos (hρ : ρ ∈ Ioc 0 M.a0) : 0 < sin ρ :=
  sin_pos_of_pos_of_lt_pi hρ.1 (hρ.2.trans_lt (a_lt_pi M))

theorem a_le_cos_cutRho (hρ : ρ ∈ Ioc 0 M.a0) : M.a0 ≤ cos ρ :=
  M.ha0_root.2.2.ge.trans (cos_le_cos_of_nonneg_of_le_pi hρ.1.le (a_lt_pi M).le hρ.2)

theorem cutClipCost_neg_of_cos_neg (hρ : ρ ∈ Ioc 0 M.a0)
    (hd : ρ - η ∈ Icc (-(F M)) (F M)) (hh : |h| ≤ 1) (hc : cos (ρ - η) < 0) :
    cutClipCost M.C_circ h ρ η < 0 := by
  have hl := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (F_mem M).2 (abs_le.mpr hd)
  rw [cos_abs, F, cos_pi_sub] at hl
  have ht := cos_lt_cos_of_nonneg_of_le_pi_div_two
    (hρ.1.le.trans hρ.2) (T_acute M).2.le (a_lt_T M)
  rw [M.ha0_root.2.2] at ht
  have hm := mul_le_mul_of_nonpos_right (abs_le.mp hh).2 hc.le
  rw [cutClipCost, neg_mul, neg_mul]
  refine mul_neg_of_neg_of_pos
    (neg_lt_zero.mpr (mul_pos (mul_pos two_pos (C_pos M)) (cut_sin_pos hρ))) ?_
  linarith only [hl, ht, a_le_cos_cutRho hρ, hm]

theorem cutClipCost_le_sines (hρ : ρ ∈ Ioc 0 M.a0) (hh : -cos η ≤ h)
    (hc : 0 ≤ cos (ρ - η)) :
    cutClipCost M.C_circ h ρ η ≤ 2 * M.C_circ * sin ρ * (sin η * sin (ρ - η)) := by
  have he : cos ρ = cos η * cos (ρ - η) - sin η * sin (ρ - η) := by
    rw [← cos_add, add_sub_cancel]
  rw [cutClipCost, neg_mul, neg_mul]
  calc
    _ ≤ -(2 * M.C_circ * sin ρ) * (cos ρ + -cos η * cos (ρ - η)) :=
      mul_le_mul_of_nonpos_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hc))
        (neg_nonpos.mpr (mul_pos (mul_pos two_pos (C_pos M)) (cut_sin_pos hρ)).le)
    _ = _ := by rw [he]; ring

private theorem cutEta_mem_of_sines_pos (hρ : 0 < ρ)
    (hη : η ∈ Icc (-(F M)) (F M)) (hd : ρ - η ∈ Icc (-(F M)) (F M))
    (hp : 0 < sin η * sin (ρ - η)) : η ∈ Ioo 0 ρ := by
  have hf := (F_mem M).2
  constructor
  · by_contra! hn
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (sin_nonpos_of_nonpos_of_neg_pi_le hn ((neg_le_neg hf).trans hη.1))
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (hn.trans hρ.le)) (hd.2.trans hf)))
  · by_contra! hn
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (sin_nonneg_of_nonneg_of_le_pi (hρ.le.trans hn) (hη.2.trans hf))
      (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hn) ((neg_le_neg hf).trans hd.1)))

theorem cutClipCost_pos_bounds (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) (hz : 0 < A + r - π)
    (hp : 0 < cutClipCost M.C_circ (trialHeight φ u A) (cutRho A r) (cutEta φ A)) :
    cutEta φ A ∈ Ioo 0 (cutRho A r) ∧
      cutClipCost M.C_circ (trialHeight φ u A) (cutRho A r) (cutEta φ A) ≤
        2 * M.C_circ * sin (cutRho A r) * (sin (cutEta φ A) * sin (cutRho A r - cutEta φ A)) := by
  have hρ := cutRho_mem hA hr hz
  have hd := cutRho_sub_eta_mem hA hr hφ
  rcases lt_or_ge (cos (cutRho A r - cutEta φ A)) 0 with hc | hc
  · exact (hp.not_ge (cutClipCost_neg_of_cos_neg hρ hd
      (abs_trialHeight_le hu (middle_sin_pos hA).le) hc).le).elim
  have hb := cutClipCost_le_sines hρ (neg_cos_cutEta_le hA hu) hc
  have hs := mul_pos (mul_pos two_pos (C_pos M)) (cut_sin_pos hρ)
  exact ⟨cutEta_mem_of_sines_pos hρ.1 (cutEta_mem hA hφ) hd
    ((mul_pos_iff_of_pos_left hs).mp (hp.trans_le hb)), hb⟩

theorem cutEta_mul_sub_le (ρ η : ℝ) : η * (ρ - η) ≤ (2 * ρ - η) ^ 2 / 8 := by
  linarith only [sq_nonneg (2 * ρ - 3 * η)]

private theorem cut_sinc_lower {v : ℝ} (hv : 0 ≤ v) : 1 - v ^ 2 / 6 ≤ sinc v := by
  rcases hv.eq_or_lt with rfl | hp
  · simp
  rw [sinc_of_ne_zero hp.ne', le_div_iff₀ hp]
  linarith only [sin_ge_sub_cube hp.le]

theorem quarter_lt_cos_mul_sinc_sq (hρ : ρ ∈ Ioc 0 M.a0) (hη : η ∈ Icc 0 ρ) :
    1 / 4 < cos ρ * sinc ((2 * ρ - η) / 2) ^ 2 := by
  have hv : (2 * ρ - η) / 2 ∈ Icc 0 M.a0 := by
    constructor <;> linarith only [hρ.1, hρ.2, hη.1, hη.2]
  have hs : 9 / 10 ≤ sinc ((2 * ρ - η) / 2) := by
    linarith only [cut_sinc_lower hv.1,
      pow_le_pow_left₀ hv.1 (hv.2.trans M.ha0_root.2.1.le) 2]
  have hc := M.ha0_root.1.trans_le (a_le_cos_cutRho hρ)
  calc
    (1 : ℝ) / 4 < 7 / 10 * (9 / 10) ^ 2 := by norm_num
    _ ≤ _ := mul_le_mul hc.le (pow_le_pow_left₀ (by norm_num) hs 2)
      (sq_nonneg _) (lt_trans (by norm_num) hc).le

theorem cut_one_sub_cos (ρ η : ℝ) :
    1 - cos (η - 2 * ρ) = (2 * ρ - η) ^ 2 / 2 * sinc ((2 * ρ - η) / 2) ^ 2 := by
  have he := cos_two_mul_eq_one_sub ((2 * ρ - η) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, ← self_mul_sinc] at he
  rw [← cos_neg (η - 2 * ρ), neg_sub, he]
  ring

theorem cut_sines_le_loss (hρ : ρ ∈ Ioc 0 M.a0) (hη : η ∈ Ioo 0 ρ) :
    2 * M.C_circ * sin ρ * (sin η * sin (ρ - η)) ≤
      M.C_circ * (1 - cos (η - 2 * ρ)) * sin (2 * ρ) := by
  have hd := sub_nonneg.mpr hη.2.le
  have hdπ := (sub_le_self ρ hη.1.le).trans (hρ.2.trans (a_lt_pi M).le)
  have hprod := mul_le_mul (sin_le hη.1.le) (sin_le hd)
    (sin_nonneg_of_nonneg_of_le_pi hd hdπ) hη.1.le
  have hq := quarter_lt_cos_mul_sinc_sq hρ (Ioo_subset_Icc_self hη)
  have hs := cut_sin_pos hρ
  calc
    _ ≤ 2 * M.C_circ * sin ρ * ((2 * ρ - η) ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left (hprod.trans (cutEta_mul_sub_le ρ η))
        (mul_pos (mul_pos two_pos (C_pos M)) hs).le
    _ = M.C_circ * sin ρ * ((2 * ρ - η) ^ 2 * (1 / 4)) := by ring
    _ ≤ M.C_circ * sin ρ * ((2 * ρ - η) ^ 2 * (cos ρ * sinc ((2 * ρ - η) / 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq.le (sq_nonneg _))
        (mul_pos (C_pos M) hs).le
    _ = _ := by rw [cut_one_sub_cos, sin_two_mul]; ring

theorem a_le_sin_of_cutEta (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hη : cutEta φ A ∈ Icc 0 (cutRho A r)) : M.a0 ≤ sin φ := by
  have hz := cutExcess_le A hr
  rw [← two_cutRho] at hz
  have hm : A - cutEta φ A ∈ Icc (T M) (F M) :=
    ⟨by linarith only [hz, hη.1, hη.2], (sub_le_self _ hη.1).trans hA.2⟩
  rw [← sin_pi_sub φ, show π - φ = A - cutEta φ A by unfold cutEta; ring]
  exact a_le_middle_sin hm

theorem sin_cutExcess_le (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hz : 0 ≤ A + r - π) : sin (A + r - π) ≤ sin (A - T M) :=
  sin_le_sin_of_le_of_le_pi_div_two ((neg_nonpos.mpr pi_div_two_pos.le).trans hz)
    ((cutTime_mem hA).2.trans (two_a_lt M).le) (cutExcess_le A hr)

private theorem cutTime_le_pi (hA : A ∈ Icc (T M) (F M)) : A - T M ≤ π :=
  (cutTime_mem hA).2.trans ((two_a_lt M).trans (half_lt_self pi_pos)).le

theorem cutRemainder_nonneg (hA : A ∈ Icc (T M) (F M)) (hφ : φ ∈ Icc 0 π) (r : ℝ) :
    0 ≤ rawLoss M.C_circ φ r * sin (A - T M) / M.a0 :=
  div_nonneg (mul_nonneg (rawLoss_nonneg (C_pos M).le hφ r)
    (sin_nonneg_of_nonneg_of_le_pi (cutTime_mem hA).1 (cutTime_le_pi hA)))
    (le_trans (by norm_num) M.ha0_root.1.le)

theorem cutRemainder_lower (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hz : 0 ≤ A + r - π) (hη : cutEta φ A ∈ Icc 0 (cutRho A r)) :
    M.C_circ * (1 - cos (cutEta φ A - 2 * cutRho A r)) * sin (2 * cutRho A r) ≤
      rawLoss M.C_circ φ r * sin (A - T M) / M.a0 := by
  have ha : 0 < M.a0 := lt_trans (by norm_num) M.ha0_root.1
  have hφ := a_le_sin_of_cutEta hA hr hη
  have hc := mul_nonneg (C_pos M).le (sub_nonneg.mpr (cos_le_one (φ - r)))
  have hs := sin_nonneg_of_nonneg_of_le_pi hz ((cutExcess_le A hr).trans (cutTime_le_pi hA))
  rw [← cutTilt_eq, two_cutRho, rawLoss, le_div_iff₀ ha, mul_right_comm _ (sin (A + r - π))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hφ hc) (sin_cutExcess_le hA hr hz)
    hs (mul_nonneg hc (ha.le.trans hφ))

theorem cutClipCost_le_remainder (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    (if 0 < A + r - π then
      cutClipCost M.C_circ (trialHeight φ u A) (cutRho A r) (cutEta φ A)
    else 0) ≤ rawLoss M.C_circ φ r * sin (A - T M) / M.a0 := by
  have hn := cutRemainder_nonneg hA hφ r
  split_ifs with hz
  · rcases le_or_gt (cutClipCost M.C_circ (trialHeight φ u A) (cutRho A r) (cutEta φ A)) 0
      with hc | hc
    · exact hc.trans hn
    obtain ⟨hη, hb⟩ := cutClipCost_pos_bounds hA hr hφ hu hz hc
    exact hb.trans ((cut_sines_le_loss (cutRho_mem hA hr hz) hη).trans
      (cutRemainder_lower hA hr hz.le (Ioo_subset_Icc_self hη)))
  exact hn

variable (P : ProfileBounds M)

theorem exitCandidate_clip_cost_le (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    sin A * (exitCandidate P φ u A (max (exitCoord M A r) (exitAngle M A)) -
      exitCandidate P φ u A (exitCoord M A r)) ≤
      rawLoss M.C_circ φ r * sin (A - T M) / M.a0 := by
  rw [exitCandidate_clip_cost P φ u r hA]
  exact cutClipCost_le_remainder hA hr hφ hu

theorem tiltI_sub_clipped_exitCandidate_ge (hA : A ∈ Icc (T M) (F M))
    (hr : r ∈ Icc (T M) (F M)) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    2 * sin A * (B P r - exitRatio M A * G P (exitCoord M A r)) ≤
      sin A * (tiltI M.C_circ φ u (φ - r) (T M) (k P r (T M)) -
        exitCandidate P φ u A (max (exitCoord M A r) (exitAngle M A))) := by
  rw [tiltI_sub_clipped_exitCandidate P φ u r hA, le_sub_iff_add_le]
  exact add_le_add le_rfl (cutClipCost_le_remainder hA hr hφ hu)

end

end DelaunayDirect.MediumAngles
