import DelaunayDirect.MediumAngles.ExitGap
import DelaunayDirect.MediumAngles.StripData

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x y s A d : ℝ}

def stripAngle (s : ℝ) : ℝ := trialAngle stripCap s

theorem saturationCap_le_stripCap : saturationCap ≤ stripCap := by
  norm_num [saturationCap, stripCap]

theorem stripAngle_spec (hs : s ∈ Icc 0 stripCap) :
    stripAngle s ∈ Icc 0 stripCap ∧ stripAngle s + sin (stripAngle s) = s - sin s := by
  obtain ⟨hd, he⟩ := trialAngle_spec stripCap_lt_pi_div_two.le hs
  exact ⟨Icc_subset_Icc_right hs.2 hd, he⟩

theorem stripAngle_eq_saturationAngle (hs : s ∈ Icc 0 saturationCap) :
    stripAngle s = saturationAngle s := by
  obtain ⟨hd, he⟩ := saturationAngle_spec hs
  exact trialAngle_eq_of stripCap_lt_pi_div_two.le
    (Icc_subset_Icc_right (hs.2.trans saturationCap_le_stripCap) hd) he

theorem saturationTrial_sinc (x : ℝ) (hs : s ∈ Icc 0 saturationCap) :
    saturationTrial P x s = sincRatio s (stripAngle s) *
      G P (π - (x + sin s) - sin (stripAngle s)) := by
  have hs' := Icc_subset_Icc_right saturationCap_le_stripCap hs
  obtain ⟨hd, he⟩ := stripAngle_spec hs'
  rw [saturationTrial_sin P x hs, sincRatio_eq hs' hd he, stripAngle_eq_saturationAngle hs]

def stripJ (x s : ℝ) : ℝ :=
  stripM P x - sin (stripAngle s) / sin s * stripG P (π - x - s + stripAngle s)

theorem stripJ_eq_exterior (x : ℝ) (hs : s ∈ Icc 0 stripCap) (hd : d ∈ Icc 0 stripCap)
    (he : d + sin d = s - sin s) :
    stripJ P x s = exteriorExpr P (x + sin s) s d := by
  have h : stripAngle s = d := trialAngle_eq_of stripCap_lt_pi_div_two.le hd he
  rw [stripJ, exteriorExpr, h, add_sub_cancel_right, sincRatio_eq hs hd he,
    show π - x - s + d = π - (x + sin s) - sin d by linarith only [he]]

theorem stripG_eq_G (hy : y ≤ P.R_zero) : stripG P y = G P y := by
  rcases lt_or_ge y (T M) with h | h
  · rw [stripG, ite_eq_left h, G_zero P h.le]
  rw [stripG, ite_eq_right h.not_gt, G, B_profile P ⟨h, hy⟩, G_of]

theorem stripG_zero (hy : y ≤ T M) : stripG P y = 0 := by
  rw [stripG_eq_G P (hy.trans (R_mem P).1.le), G_zero P hy]

theorem stripM_eq_B (hx : x ≤ P.R_zero) : stripM P x = B P x := by
  rw [stripM, stripG_eq_G P hx, G]
  ring

theorem V_ext_deriv_strictMono : StrictMonoOn (deriv P.V_ext) (domExt M.a0) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) ?_
    (fun r hr => P.hV_ext_convex r (interior_subset hr))
  intro r hr
  have hd := differentiableAt_of_deriv_ne_zero (P.hV_ext_convex r hr).ne'
  exact hd.continuousAt.continuousWithinAt

theorem V_ext_strictMono_after_R : StrictMonoOn P.V_ext (Icc P.R_zero (204 / 100)) := by
  have hR := profile_mem_domExt P (right_mem_Icc.mpr (R_mem P).1.le)
  have sub : Icc P.R_zero (204 / 100) ⊆ domExt M.a0 := Icc_subset_Icc_left hR.1
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ ?_
  · exact (show ContinuousOn P.V_ext (domExt M.a0) from
      fun r hr => (P.hV_ext_reg.2 r hr).2.continuousWithinAt).mono sub
  intro r hr
  have hm := sub (interior_subset hr)
  rw [interior_Icc] at hr
  exact P.hR_deriv.symm.trans_lt (V_ext_deriv_strictMono P hR hm hr.1)

theorem G_le_stripG (hy : y ≤ 204 / 100) : G P y ≤ stripG P y := by
  rcases le_total y P.R_zero with h | h
  · exact (stripG_eq_G P h).ge
  have hF : y ≤ F M := by
    unfold F
    linarith only [hy, (T_bounds M).2, pi_gt_d4]
  have hv := (V_ext_strictMono_after_R P).monotoneOn
    (left_mem_Icc.mpr (h.trans hy)) ⟨h, hy⟩ h
  rw [G, B_tail P ⟨h, hF⟩, stripG, ite_eq_right ((R_mem P).1.trans_le h).not_gt, G_of]
  exact add_le_add_right ((mul_le_of_le_one_right (VR_pos P).le
    (sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _)))).trans hv) _

theorem strip_arguments_le (hA : A ∈ stripBand) (hs : s ∈ Icc 0 stripCap)
    (hd : d ∈ Icc 0 stripCap) :
    A - sin s ≤ 204 / 100 ∧ π - A - sin d ≤ 204 / 100 := by
  have hsin := sin_nonneg_of_nonneg_of_le_pi hs.1 (strip_lt_pi hs).le
  have hdin := sin_nonneg_of_nonneg_of_le_pi hd.1 (strip_lt_pi hd).le
  exact ⟨(sub_le_self _ hsin).trans hA.2, (sub_le_self _ hdin).trans (sub_le_comm.mp hA.1)⟩

theorem stripJ_le_saturationGap (hx : x ≤ P.R_zero) (hs : s ∈ Icc 0 saturationCap)
    (hA : x + sin s ∈ stripBand) :
    stripJ P x s ≤ B P x - saturationTrial P x s := by
  have hs' := Icc_subset_Icc_right saturationCap_le_stripCap hs
  obtain ⟨hd, he⟩ := stripAngle_spec hs'
  have hy := (strip_arguments_le hA hs' hd).2
  rw [stripJ_eq_exterior P x hs' hd he, exteriorExpr, add_sub_cancel_right,
    stripM_eq_B P hx, saturationTrial_sinc P x hs]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (G_le_stripG P hy)
    (sincRatio_nonneg hs' hd)) _

theorem saturation_not_mem_contact (x : ℝ) (hs : T M ≤ s) : (x, s) ∉ stripContactCover := by
  intro h
  have hu : |s - 0.71225316590| ≤ 0.009 := h.2
  linarith only [(abs_le.mp hu).2, hs, (T_bounds M).1]

theorem saturation_mem_exterior (hs : s ∈ Icc (T M) saturationCap) (hA : A ∈ stripBand) :
    stripExterior A s :=
  ⟨hA, Icc_subset_Icc (T_acute M).1.le saturationCap_le_stripCap hs,
    saturation_not_mem_contact _ hs.1⟩

theorem saturationTrial_le_of_exterior
    (hgap : ∀ A s, stripExterior A s → ∀ d ∈ Icc 0 stripCap, d + sin d = s - sin s →
      0 ≤ exteriorExpr P A s d)
    (hx : x ≤ P.R_zero) (hs : s ∈ Icc (T M) saturationCap) (hA : x + sin s ∈ stripBand) :
    saturationTrial P x s ≤ B P x := by
  have hout := saturation_mem_exterior hs hA
  obtain ⟨hd, he⟩ := stripAngle_spec hout.2.1
  have hj : 0 ≤ stripJ P x s := by
    rw [stripJ_eq_exterior P x hout.2.1 hd he]
    exact hgap _ _ hout _ hd he
  exact sub_nonneg.mp (hj.trans (stripJ_le_saturationGap P hx
    (Icc_subset_Icc_left (T_acute M).1.le hs) hA))

end

end DelaunayDirect.MediumAngles
