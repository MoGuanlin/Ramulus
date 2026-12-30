import DelaunayDirect.MediumAngles.StripBound
import DelaunayDirect.MediumAngles.SaturationTail

namespace DelaunayDirect.MixedFaces

open DirectModel MediumAngles Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {s x : ℝ}

theorem saturationAngle_return (hs : s ∈ Icc 0 saturationCap) :
    R_b (s - saturationAngle s) = saturationAngle s ∧ T_b (s - saturationAngle s) = s := by
  obtain ⟨hd, he⟩ := saturationAngle_spec hs
  set d := saturationAngle s
  have hπ : s < π / 2 := hs.2.trans_lt saturationCap_acute.2
  have hc : 0 < cos ((s - d) / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith only [hd.2, pi_pos], by linarith only [hπ, hd.1, pi_pos]⟩
  have hb : s - d = 2 * sin ((s + d) / 2) * cos ((s - d) / 2) := by
    rw [← sin_add_sin]
    linarith only [he]
  have hr : R_b (s - d) = d := by
    have h : (s - d) / (2 * cos ((s - d) / 2)) = sin ((s + d) / 2) :=
      (div_eq_iff (mul_pos zero_lt_two hc).ne').mpr (by linarith only [hb])
    rw [R_b, h, arcsin_sin (by linarith only [hd.1, hd.2, pi_pos])
      (by linarith only [hd.2, hπ])]
    ring
  exact ⟨hr, by rw [T_b, hr, sub_add_cancel]⟩

theorem contact_coordinates (hc : (x, s) ∈ stripContactCover) (hs : s ∈ Icc 0 saturationCap) :
    x ∈ Icc (1 : ℝ) (135 / 100) ∧ π - x - s + saturationAngle s ∈ Icc (1 : ℝ) (135 / 100) ∧
    s - saturationAngle s ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (show |x - 1.28688870224| ≤ 0.009 from hc.1)
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp (show |s - 0.71225316590| ≤ 0.009 from hc.2)
  obtain ⟨hd, he⟩ := saturationAngle_spec hs
  have hsd := sin_nonneg_of_nonneg_of_le_pi hd.1
    (hd.2.trans (strip_lt_pi (Icc_subset_Icc_right saturationCap_le_stripCap hs)).le)
  have hu : s ≤ 0.73 := by linarith only [hs₂]
  have hl : 0.63 ≤ s - saturationAngle s := by
    linarith only [he, hsd, hs₁, sin_ge_sub_cube hs.1, pow_le_pow_left₀ hs.1 hu 3]
  have hb := (sub_le_self s hd.1).trans hu
  exact ⟨⟨by linarith only [hx₁], by linarith only [hx₂]⟩,
    ⟨by linarith only [pi_gt_d4, hx₂, hb], by linarith only [pi_lt_d4, hx₁, hl]⟩,
    ⟨by linarith only [hl], by linarith only [hb]⟩⟩

theorem stripJ_nonneg_contact (hc : (x, s) ∈ stripContactCover) (hs : s ∈ Icc 0 saturationCap) :
    0 ≤ stripJ P x s := by
  obtain ⟨hx, hy, hb⟩ := contact_coordinates hc hs
  have hdom : Icc (1 : ℝ) (135 / 100) ⊆ domR := Icc_subset_Icc_left (by norm_num)
  have ht : T M ≤ 1 := by linarith only [(T_bounds M).2]
  have hδ : π - x - (π - x - s + saturationAngle s) = s - saturationAngle s := by ring
  have hm := M.hM_nonneg _ (hdom hx) _ (hdom hy) (hδ.symm ▸ hb.1) (hδ.symm ▸ hb.2)
  obtain ⟨hr, ht'⟩ := saturationAngle_return hs
  rw [M_of, hδ, d_ratio, hr, ht'] at hm
  rw [stripJ, stripAngle_eq_saturationAngle hs, stripM_eq_profile P (ht.trans hx.1),
    stripG_eq_profile P (ht.trans hy.1), G_of, P.hV_ext_agree _ (hdom hx),
    P.hV_ext_agree _ (hdom hy)]
  exact hm

variable (O : OutsideSign P) (Q : TightSign P)
include O Q

theorem saturationTrial_le_to_R (hx : x ∈ Icc 0 P.R_zero) (hs : s ∈ Icc 0 saturationCap) :
    saturationTrial P x s ≤ B P x := by
  by_cases hA : x + sin s ∈ stripBand
  · have hj : 0 ≤ stripJ P x s := by
      by_cases hc : (x, s) ∈ stripContactCover
      · exact stripJ_nonneg_contact P hc hs
      exact (O.stripJ_pos P (Icc_subset_Icc_right saturationCap_le_stripCap hs) hA hc).le
    exact sub_nonneg.mp (hj.trans (stripJ_le_saturationGap P hx.2 hs hA))
  exact (Q.off_strip P hx hs hA).le

theorem saturationTrial_le_all (hx : x ∈ Icc 0 π) (hs : s ∈ Icc 0 saturationCap) :
    saturationTrial P x s ≤ B P x := by
  rcases le_total x P.R_zero with hr | hr
  · exact saturationTrial_le_to_R P O Q ⟨hx.1, hr⟩ hs
  rcases le_total x (F M) with hf | hf
  · have hr₀ := (T_acute M).1.le.trans (R_mem P).1.le
    have hR := saturationTrial_le_to_R P O Q (right_mem_Icc.mpr hr₀) hs
    have hw := (div_le_one (sub_pos.mpr (R_mem P).2)).mpr (sub_le_sub_right hf P.R_zero)
    exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hR)).trans
      (saturationGap_tail_chord P ⟨hr, hf⟩ hs))
  rw [saturationTrial_zero_of_F_le P hf hs, B_zero P hf]

end

end DelaunayDirect.MixedFaces
