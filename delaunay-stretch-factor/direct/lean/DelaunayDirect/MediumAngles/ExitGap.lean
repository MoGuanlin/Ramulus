import DelaunayDirect.MediumAngles.ExitAngle

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {A r s x : ℝ}

theorem G_zero (hr : r ≤ T M) : G P r = 0 := by
  rw [G, B_cos P hr]
  ring

theorem B_pos_mid (hr : r ∈ Ico (T M) (F M)) : 0 < B P r := by
  rcases le_total r P.R_zero with h | h
  · have hx : r ∈ Icc (T M) P.R_zero := ⟨hr.1, h⟩
    rw [B_profile P hx]
    exact (P.hV_ext_reg.2 r (profile_mem_domExt P hx)).1
  have hq := (div_lt_one (sub_pos.mpr (R_mem P).2)).mpr (sub_lt_sub_right hr.2 P.R_zero)
  have hp := (sub_pos.mpr hq).trans_le (B_tail_ratio P ⟨h, hr.2.le⟩)
  simpa only [zero_mul] using (lt_div_iff₀ (VR_pos P)).mp hp

theorem B_nonneg_mid (hr : r ∈ Icc (T M) (F M)) : 0 ≤ B P r := by
  rcases hr.2.eq_or_lt with h | h
  · exact (B_zero P h.ge).ge
  exact (B_pos_mid P ⟨hr.1, h⟩).le

theorem exitRatio_pos (hA : A ∈ Icc (T M) (F M)) : 0 < exitRatio M A := by
  have hf := end_acute (exitAngle_mem hA)
  have ha : 0 < M.a0 := by linarith only [M.ha0_root.1]
  exact div_pos (sin_pos_of_pos_of_lt_pi hf.1 (hf.2.trans (half_lt_self pi_pos)))
    (ha.trans_le (a_le_middle_sin hA))

theorem exitCoord_F_lt_T (hA : A ∈ Icc (T M) (F M)) :
    exitCoord M A (F M) < T M := by
  rw [exitCoord, F, sub_sub_cancel]
  exact sub_lt_self _ ((exitAngle_mem hA).1.trans (exitAngle_lt_shift hA))

theorem exitGap_of_coord_le_T (hr : r ∈ Icc (T M) (F M)) (hy : exitCoord M A r ≤ T M) :
    exitRatio M A * G P (exitCoord M A r) ≤ B P r := by
  rw [G_zero P hy, mul_zero]
  exact B_nonneg_mid P hr

def saturationCap : ℝ := 88 / 100

theorem saturationCap_acute : saturationCap ∈ Ioo 0 P_pi2 := by
  unfold saturationCap P_pi2
  exact ⟨by norm_num, by linarith only [pi_gt_d4]⟩

theorem saturationCap_mem (M : MatchingRootBounds) : saturationCap ∈ Ioo (T M) (F M) := by
  unfold saturationCap F
  constructor <;> linarith only [(T_bounds M).2, pi_gt_d4]

theorem CutSign.strict (C : CutSign P) (hA : A ∈ Icc saturationCap (F M))
    (hr : r ∈ Icc (T M) (F M)) (hy : T M < exitCoord M A r) :
    exitRatio M A * G P (exitCoord M A r) < B P r := by
  have hm := Icc_subset_Icc_left (saturationCap_mem M).1.le hA
  obtain ⟨hf, he⟩ := exitAngle_spec hm
  exact C A hm r hr hA.1 _ hf he hy

theorem exitGap_large (C : CutSign P) (hA : A ∈ Icc saturationCap (F M))
    (hr : r ∈ Icc (T M) (F M)) :
    exitRatio M A * G P (exitCoord M A r) ≤ B P r := by
  rcases le_or_gt (exitCoord M A r) (T M) with hy | hy
  · exact exitGap_of_coord_le_T P hr hy
  exact (C.strict P hA hr hy).le

theorem exitGap_large_eq_iff (C : CutSign P) (hA : A ∈ Icc saturationCap (F M))
    (hr : r ∈ Icc (T M) (F M)) :
    exitRatio M A * G P (exitCoord M A r) = B P r ↔ r = F M := by
  constructor
  · intro he
    have hy := le_of_not_gt fun h => (C.strict P hA hr h).ne he
    rw [G_zero P hy, mul_zero] at he
    exact hr.2.eq_or_lt.resolve_right fun h => (B_pos_mid P ⟨hr.1, h⟩).ne he
  rintro rfl
  have hm := Icc_subset_Icc_left (saturationCap_mem M).1.le hA
  rw [G_zero P (exitCoord_F_lt_T hm).le, mul_zero, B_zero P le_rfl]

def trialAngle (c s : ℝ) : ℝ :=
  Function.invFunOn (fun d => d + sin d) (Icc 0 c) (s - sin s)

theorem trialAngle_eq_of {c d : ℝ} (hc : c ≤ P_pi2) (hd : d ∈ Icc 0 c)
    (he : d + sin d = s - sin s) : trialAngle c s = d := by
  rw [trialAngle, ← he]
  have hm := add_sin_strictMono.mono (Icc_subset_Icc_right hc)
  exact hm.injOn.leftInvOn_invFunOn hd

theorem trialAngle_spec {c : ℝ} (hc : c ≤ P_pi2) (hs : s ∈ Icc 0 c) :
    trialAngle c s ∈ Icc 0 s ∧ trialAngle c s + sin (trialAngle c s) = s - sin s := by
  have hp := sin_nonneg_of_nonneg_of_le_pi hs.1
    (hs.2.trans (hc.trans (half_lt_self pi_pos).le))
  have ht : s - sin s ∈ Icc (0 + sin 0) (s + sin s) := by
    rw [sin_zero, add_zero]
    exact ⟨sub_nonneg.mpr (sin_le hs.1), (sub_le_self _ hp).trans (le_add_of_nonneg_right hp)⟩
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc hs.1
    (continuous_id'.add continuous_sin).continuousOn ht
  rw [trialAngle_eq_of hc (Icc_subset_Icc_right hs.2 hd) he]
  exact ⟨hd, he⟩

def saturationAngle (s : ℝ) : ℝ := trialAngle saturationCap s

theorem saturationAngle_eq_of {d : ℝ} (hd : d ∈ Icc 0 saturationCap)
    (he : d + sin d = s - sin s) : saturationAngle s = d :=
  trialAngle_eq_of saturationCap_acute.2.le hd he

theorem saturationAngle_spec (hs : s ∈ Icc 0 saturationCap) :
    saturationAngle s ∈ Icc 0 s ∧ saturationAngle s + sin (saturationAngle s) = s - sin s :=
  trialAngle_spec saturationCap_acute.2.le hs

theorem saturationAngle_eq_exitAngle (hA : A ∈ Icc (T M) saturationCap) :
    saturationAngle A = exitAngle M A := by
  have hm := Icc_subset_Icc_right (saturationCap_mem M).2.le hA
  obtain ⟨hf, he⟩ := exitAngle_spec hm
  exact saturationAngle_eq_of ⟨hf.1.le, hf.2.trans (saturationCap_mem M).1.le⟩ he

def saturationTrial (x s : ℝ) : ℝ :=
  sin (saturationAngle s) / sin s * G P (π - x - s + saturationAngle s)

theorem saturationTrial_zero (x : ℝ) : saturationTrial P x 0 = 0 := by
  rw [saturationTrial, sin_zero, div_zero, zero_mul]

theorem saturationTrial_arg_mem (hx : x ∈ Icc 0 π) (hs : s ∈ Icc 0 saturationCap) :
    π - x - s + saturationAngle s ∈ Icc (-saturationCap) π := by
  obtain ⟨hd, _⟩ := saturationAngle_spec hs
  constructor <;> linarith only [hd.1, hd.2, hs.2, hx.1, hx.2]

theorem saturationTrial_sin (x : ℝ) (hs : s ∈ Icc 0 saturationCap) :
    saturationTrial P x s = sin (saturationAngle s) / sin s *
      G P (π - (x + sin s) - sin (saturationAngle s)) := by
  rw [saturationTrial, show π - x - s + saturationAngle s =
    π - (x + sin s) - sin (saturationAngle s) by linarith only [(saturationAngle_spec hs).2]]

theorem saturationTrial_eq_exit (r : ℝ) (hA : A ∈ Icc (T M) saturationCap) :
    saturationTrial P r A = exitRatio M A * G P (exitCoord M A r) := by
  rw [saturationTrial, saturationAngle_eq_exitAngle hA, exitRatio, exitCoord, exitShift,
    sub_sub_eq_add_sub, add_sub_right_comm]

theorem exitGap_of_saturation (C : CutSign P)
    (hsat : ∀ x ∈ Icc (T M) (F M), ∀ s ∈ Icc (T M) saturationCap, saturationTrial P x s ≤ B P x)
    (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M)) :
    exitRatio M A * G P (exitCoord M A r) ≤ B P r := by
  rcases le_total A saturationCap with h | h
  · rw [← saturationTrial_eq_exit P r ⟨hA.1, h⟩]
    exact hsat r hr A ⟨hA.1, h⟩
  exact exitGap_large P C ⟨h, hA.2⟩ hr

end

end DelaunayDirect.MediumAngles
