import DelaunayDirect.MediumAngles.ExitArgmin
import DelaunayDirect.MediumAngles.ExitOrder

namespace DelaunayDirect.MediumAngles

open Filter Real Set Topology

noncomputable section

variable (M : MatchingRootBounds)

def exitKappa (A : ℝ) : ℝ :=
  sin A * cos (exitAngle M A) * exitSlope M A - cos A * sin (exitAngle M A)

def exitEll (A : ℝ) : ℝ := sin A * sin (exitAngle M A) * (1 - exitSlope M A)

def exitTheta (φ A y : ℝ) : ℝ := exitCoord M A y - φ

def exitOmega (φ A y : ℝ) : ℝ := 1 - cos (exitTheta M φ A y)

def exitN (A y g : ℝ) : ℝ :=
  -cos (y - exitAngle M A) + 2 * sin (exitAngle M A) * g / M.C_circ

variable {M} (P : ProfileBounds M) {φ u A y g : ℝ}

def exitH₀ (A y g : ℝ) : ℝ := 2 * (exitKappa M A * G P y - exitEll M A * g)

def exitH (φ A y g : ℝ) : ℝ := exitH₀ P A y g - M.C_circ * exitOmega M φ A y * sin φ

structure IsExitSlope (φ u A y g : ℝ) : Prop where
  incident : g ∈ Icc (derivWithin (G P) (Iic y) y) (derivWithin (G P) (Ici y) y)
  stationary : exitN M A y g = trialHeight φ u A * cos (exitTheta M φ A y)

theorem G_hasDerivWithinAt_of_B {J : Set ℝ} {p : ℝ} (hp : HasDerivWithinAt (B P) p J y) :
    HasDerivWithinAt (G P) (M.C_circ * sin y + p) J y := by
  have hc := ((hasDerivAt_cos y).const_mul M.C_circ).const_sub 1
  rw [mul_neg, neg_neg] at hc
  exact hc.hasDerivWithinAt.fun_add hp

theorem G_differentiableWithinAt_sides (y : ℝ) :
    DifferentiableWithinAt ℝ (G P) (Iic y) y ∧ DifferentiableWithinAt ℝ (G P) (Ici y) y := by
  obtain ⟨hl, hr⟩ := B_differentiableWithinAt_sides P y
  exact ⟨(G_hasDerivWithinAt_of_B P hl.hasDerivWithinAt).differentiableWithinAt,
    (G_hasDerivWithinAt_of_B P hr.hasDerivWithinAt).differentiableWithinAt⟩

theorem G_left_deriv_zero (hy : y ≤ T M) : derivWithin (G P) (Iic y) y = 0 := by
  have hd : HasDerivWithinAt (G P) 0 (Iic y) y :=
    (hasDerivWithinAt_const _ _ _).congr_of_mem
      (fun _ hz => G_zero P (le_trans hz hy)) self_mem_Iic
  exact hd.derivWithin (uniqueDiffWithinAt_Iic _)

namespace IsExitSlope

variable {P}

theorem eq_of_hasDerivAt (hg : IsExitSlope P φ u A y g) {m : ℝ} (hd : HasDerivAt (G P) m y) :
    g = m := by
  have hi := hg.incident
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _), Icc_self] at hi
  exact hi

theorem below_T (hg : IsExitSlope P φ u A y g) (hy : y < T M) : g = 0 := by
  refine hg.eq_of_hasDerivAt ((hasDerivAt_const y 0).congr_of_eventuallyEq ?_)
  filter_upwards [Iic_mem_nhds hy] with z hz
  exact G_zero P hz

theorem mid (hg : IsExitSlope P φ u A y g) (hy : y ∈ Ioo (T M) (F M)) :
    g = M.C_circ * sin y + midSlope P y :=
  hg.eq_of_hasDerivAt ((G_hasDerivWithinAt_of_B P
    (B_mid_hasDerivWithinAt P (Ioo_subset_Icc_self hy))).hasDerivAt (Icc_mem_nhds hy.1 hy.2))

theorem above_F (hg : IsExitSlope P φ u A y g) (hy : F M < y) : g = M.C_circ * sin y := by
  have hd := G_hasDerivWithinAt_of_B P (B_zero_hasDerivWithinAt P hy.le)
  rw [add_zero] at hd
  exact hg.eq_of_hasDerivAt (hd.hasDerivAt (Ici_mem_nhds hy))

theorem at_T (hg : IsExitSlope P φ u A (T M) g) :
    g ∈ Icc 0 (M.C_circ * sin (T M) + deriv P.V_ext (T M)) := by
  have hi := hg.incident
  rwa [G_left_deriv_zero P le_rfl,
    (G_slope_jump_T P).2.1.derivWithin (uniqueDiffWithinAt_Ici _)] at hi

theorem at_F (hg : IsExitSlope P φ u A (F M) g) :
    g ∈ Icc (M.C_circ * sin (F M) + midSlope P (F M)) (M.C_circ * sin (F M)) := by
  have hl := (G_hasDerivWithinAt_of_B P
    (B_mid_hasDerivWithinAt P (right_mem_Icc.mpr (T_lt_F M).le))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE (T_lt_F M))
  have hr := G_hasDerivWithinAt_of_B P (B_zero_hasDerivWithinAt P le_rfl)
  have hi := hg.incident
  rwa [hl.derivWithin (uniqueDiffWithinAt_Iic _), hr.derivWithin (uniqueDiffWithinAt_Ici _),
    add_zero] at hi

end IsExitSlope

theorem exitCost_hasDerivWithinAt_G (φ u A : ℝ) {J : Set ℝ}
    (hg : HasDerivWithinAt (G P) g J y) :
    HasDerivWithinAt (exitCost P φ u A)
      (M.C_circ * (exitN M A y g - trialHeight φ u A * cos (exitTheta M φ A y))) J y := by
  unfold exitCost
  simp only [← untiltedK_saturation, untiltedK]
  have hk := ((((hasDerivAt_id' y).sub_const (exitAngle M A)).sin.const_mul M.C_circ).const_sub
    (DirectModel.P_pi2 - exitAngle M A - 1 * sin (exitAngle M A))).hasDerivWithinAt.fun_add
      (hg.const_mul (2 * sin (exitAngle M A)))
  have hh := ((hasDerivAt_id' y).const_sub (exitOrientation M φ A)).sin.const_mul
    (M.C_circ * trialHeight φ u A)
  refine (hk.fun_add hh.hasDerivWithinAt).congr_deriv ?_
  rw [exitN, exitTheta, ← exitOrientation_sub]
  field_simp [(C_pos M).ne']
  ring

theorem exitN_strictMono (y : ℝ) (hA : A ∈ Icc (T M) (F M)) : StrictMono (exitN M A y) := by
  intro g g' h
  exact add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left h (mul_pos two_pos (sin_exitAngle_pos hA))) (C_pos M)) _

theorem exitMinimum_incident_signs (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M))
    (hy : IsExitMin P φ u A y) :
    trialHeight φ u A * cos (exitTheta M φ A y) ∈
      Icc (exitN M A y (derivWithin (G P) (Iic y) y))
          (exitN M A y (derivWithin (G P) (Ici y) y)) := by
  have hi := exitMinimum_interior P hu hA hy.1 hy.2
  have hs := exitMinimum_deriv_signs P (Ioo_subset_Icc_self hA) hi hy.2
  obtain ⟨dl, dr⟩ := G_differentiableWithinAt_sides P y
  rw [(exitCost_hasDerivWithinAt_G P φ u A dl.hasDerivWithinAt).derivWithin
        (uniqueDiffWithinAt_Iic _),
      (exitCost_hasDerivWithinAt_G P φ u A dr.hasDerivWithinAt).derivWithin
        (uniqueDiffWithinAt_Ici _)] at hs
  exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_right hs.1 (C_pos M)),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hs.2 (C_pos M))⟩

theorem exitMinimum_existsUnique_slope (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M))
    (hy : IsExitMin P φ u A y) : ∃! g, IsExitSlope P φ u A y g := by
  have hs := exitMinimum_incident_signs P hu hA hy
  have hm := exitN_strictMono y (Ioo_subset_Icc_self hA)
  have hc : Continuous (exitN M A y) := by unfold exitN; fun_prop
  obtain ⟨g, hi, he⟩ := intermediate_value_Icc (hm.le_iff_le.mp (hs.1.trans hs.2))
    hc.continuousOn hs
  exact ⟨g, ⟨hi, he⟩, fun _ hg => hm.injective (hg.stationary.trans he.symm)⟩

theorem exitRatio_hasDerivWithinAt (hA : A ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (exitRatio M) (exitKappa M A / sin A ^ 2) (Icc (T M) (F M)) A := by
  refine ((exitAngle_hasDerivWithinAt hA).sin.fun_div (hasDerivAt_sin A).hasDerivWithinAt
    (middle_sin_pos hA).ne').congr_deriv ?_
  unfold exitKappa
  ring

theorem exitCoord_hasDerivAt (y : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    HasDerivAt (fun a => exitCoord M a y) (exitSlope M A - 1) A := by
  have hd := ((hasDerivAt_id' A).fun_sub (exitAngle_hasDerivAt hA)).const_sub (π - y)
  exact hd.congr_deriv (neg_sub ..)

private theorem cot_deriv (hs : sin A ≠ 0) : HasDerivAt cot (-1 / sin A ^ 2) A := by
  rw [show cot = fun a => cos a / sin a from funext cot_eq_cos_div_sin]
  refine ((hasDerivAt_cos A).fun_div (hasDerivAt_sin A) hs).congr_deriv ?_
  apply congrArg (· / sin A ^ 2)
  linarith only [sin_sq_add_cos_sq A]

def exitFormula (M : MatchingRootBounds) (φ u A r z : ℝ) : ℝ :=
  1 - M.C_circ * cos r + 2 * exitRatio M A * z +
    M.C_circ * (1 - cos (r - φ)) * sin φ * cot A + M.C_circ * u * sin (r - φ)

theorem exitCandidate_eq_formula (φ u y : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    exitCandidate P φ u A y = exitFormula M φ u A (exitCoord M A y) (G P y) := by
  rw [exitCandidate_eq P φ u y hA]
  rw [exitD_eq, exitCoord_involutive M A y]
  rfl

theorem exitFormula_r (φ u y g : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    M.C_circ * sin (exitCoord M A y) - 2 * exitRatio M A * g +
      M.C_circ * sin (exitTheta M φ A y) * sin φ * cot A +
      M.C_circ * u * cos (exitTheta M φ A y) =
      -(M.C_circ * (exitN M A y g - trialHeight φ u A * cos (exitTheta M φ A y)) / sin A) := by
  have hc : -cos (y - exitAngle M A) = cos (A + exitCoord M A y) := by
    rw [← cos_pi_sub, show π - (y - exitAngle M A) = A + exitCoord M A y by
      unfold exitCoord exitShift
      ring]
  have hr : cos (exitCoord M A y) =
      cos (exitTheta M φ A y) * cos φ - sin (exitTheta M φ A y) * sin φ := by
    rw [← cos_add, exitTheta, sub_add_cancel]
  rw [exitN, hc, cos_add A, hr, exitRatio, trialHeight, cot_eq_cos_div_sin]
  field_simp [(middle_sin_pos hA).ne', (C_pos M).ne']
  ring

private theorem exitFormula_deriv (φ u : ℝ) {J : Set ℝ} {R W : ℝ → ℝ} {v : ℝ}
    (hA : A ∈ Ioo (T M) (F M)) (hr : R A = exitCoord M A y) (hw : W A = G P y)
    (hd : HasDerivWithinAt R v J A)
    (hb : HasDerivWithinAt W (g * (exitSlope M A - 1 - v)) J A) :
    HasDerivWithinAt (fun a => exitFormula M φ u a (R a) (W a))
      (exitH P φ A y g / sin A ^ 2 +
        v * (-(M.C_circ * (exitN M A y g - trialHeight φ u A * cos (exitTheta M φ A y)) /
          sin A))) J A := by
  have ha := Ioo_subset_Icc_self hA
  have hs := (middle_sin_pos ha).ne'
  have hp := (exitRatio_hasDerivWithinAt ha).hasDerivAt (Icc_mem_nhds hA.1 hA.2)
  have hD := ((hd.cos.const_mul M.C_circ).const_sub 1).fun_add
    ((hp.hasDerivWithinAt.const_mul 2).fun_mul hb)
  have ht := hd.sub_const φ
  have hl := (((ht.cos.const_sub 1).const_mul M.C_circ).mul_const (sin φ)).fun_mul
    (cot_deriv hs).hasDerivWithinAt
  refine ((hD.fun_add hl).fun_add (ht.sin.const_mul (M.C_circ * u))).congr_deriv ?_
  rw [hr, hw, ← exitFormula_r φ u y g ha]
  unfold exitH exitH₀ exitEll exitOmega exitTheta exitRatio
  field_simp
  ring

theorem exitFormula_fixed_r (φ u : ℝ) (hA : A ∈ Ioo (T M) (F M))
    {W : ℝ → ℝ} {J : Set ℝ} (he : W y = G P y) (hg : HasDerivWithinAt W g J y) :
    let r := exitCoord M A y
    HasDerivWithinAt (fun a => exitFormula M φ u a r (W (exitCoord M a r)))
      (exitH P φ A y g / sin A ^ 2) ((fun a => exitCoord M a r) ⁻¹' J) A := by
  let r := exitCoord M A y
  let Y := fun a => exitCoord M a r
  have hY : Y A = y := exitCoord_involutive M A y
  have hd := hg.comp_of_eq A (s := Y ⁻¹' J) (h := Y) (exitCoord_hasDerivAt r hA).hasDerivWithinAt
    (fun _ hz => hz) hY.symm
  have h := exitFormula_deriv P φ u (g := g) (R := fun _ => r) (W := W ∘ Y) hA rfl
    ((congrArg W hY).trans he) (hasDerivWithinAt_const _ _ _) (by rwa [sub_zero])
  rw [zero_mul, add_zero] at h
  exact h

theorem exitCandidate_fixed_r_hasDerivWithinAt (φ u : ℝ) (hA : A ∈ Ioo (T M) (F M))
    {J : Set ℝ} (hg : HasDerivWithinAt (G P) g J y) :
    let r := exitCoord M A y
    HasDerivWithinAt (fun a => exitCandidate P φ u a (exitCoord M a r))
      (exitH P φ A y g / sin A ^ 2) ((fun a => exitCoord M a r) ⁻¹' J) A := by
  have he (a : ℝ) (ha : a ∈ Icc (T M) (F M)) (r : ℝ) :
      exitCandidate P φ u a (exitCoord M a r) = exitFormula M φ u a r (G P (exitCoord M a r)) := by
    rw [exitCandidate_eq_formula P φ u _ ha, exitCoord_involutive M a r]
  refine (exitFormula_fixed_r P φ u hA rfl hg).congr_of_eventuallyEq ?_
    (he A (Ioo_subset_Icc_self hA) _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hA.1 hA.2)] with a ha
  exact he a ha _

theorem exitCandidate_fixed_r_sides (φ u y : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    let r := exitCoord M A y
    let L := fun a => exitCandidate P φ u a (exitCoord M a r)
    HasDerivWithinAt L (exitH P φ A y (derivWithin (G P) (Ici y) y) / sin A ^ 2) (Iic A) A ∧
    HasDerivWithinAt L (exitH P φ A y (derivWithin (G P) (Iic y) y) / sin A ^ 2) (Ici A) A := by
  obtain ⟨hl, hr⟩ := G_differentiableWithinAt_sides P y
  have hm : AntitoneOn (fun a => exitCoord M a (exitCoord M A y)) (Icc (T M) (F M)) :=
    fun _ hx _ hz h => sub_le_sub_left ((exitShift_strictMono M).monotoneOn hx hz h) _
  have ha := Ioo_subset_Icc_self hA
  have hn := Icc_mem_nhds hA.1 hA.2
  constructor
  · refine (exitCandidate_fixed_r_hasDerivWithinAt P φ u hA hr.hasDerivWithinAt)
      |>.mono_of_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with a h ha'
    exact (exitCoord_involutive M A y).symm.trans_le (hm h ha ha')
  · refine (exitCandidate_fixed_r_hasDerivWithinAt P φ u hA hl.hasDerivWithinAt)
      |>.mono_of_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with a h ha'
    exact (hm ha h ha').trans_eq (exitCoord_involutive M A y)

theorem exitFormula_fixed_r_affine (φ u y g : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    let r := exitCoord M A y
    HasDerivAt (fun a => exitFormula M φ u a r (G P y + g * (exitCoord M a r - y)))
      (exitH P φ A y g / sin A ^ 2) A := by
  have hd := (((hasDerivAt_id' y).sub_const y).const_mul g).const_add (G P y)
  rw [mul_one] at hd
  simpa only [preimage_univ, hasDerivWithinAt_univ] using
    exitFormula_fixed_r P φ u (y := y) hA (J := univ) (by simp) hd.hasDerivWithinAt

def exitCandidateA (φ u A y g : ℝ) : ℝ :=
  exitH P φ A y g / sin A ^ 2 + M.C_circ * (1 - exitSlope M A) *
    (exitN M A y g - trialHeight φ u A * cos (exitTheta M φ A y)) / sin A

theorem exitCandidate_fixed_y_hasDerivAt (φ u y g : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    HasDerivAt (fun a => exitCandidate P φ u a y) (exitCandidateA P φ u A y g) A := by
  have hd := exitFormula_deriv P φ u (g := g) (J := univ) (R := fun a => exitCoord M a y)
    (W := fun _ => G P y) hA rfl rfl (exitCoord_hasDerivAt y hA).hasDerivWithinAt
    (by rw [sub_self, mul_zero]; exact hasDerivWithinAt_const _ _ _)
  rw [hasDerivWithinAt_univ] at hd
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold exitCandidateA
    ring
  filter_upwards [Icc_mem_nhds hA.1 hA.2] with a ha
  exact exitCandidate_eq_formula P φ u y ha

theorem exitCandidateA_independent (φ u y g g' : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    exitCandidateA P φ u A y g = exitCandidateA P φ u A y g' :=
  (exitCandidate_fixed_y_hasDerivAt P φ u y g hA).unique
    (exitCandidate_fixed_y_hasDerivAt P φ u y g' hA)

theorem exitN_zero_of_exitOmega_eq_zero (hΩ : exitOmega M φ A y = 0) :
    exitN M A y 0 = cos (φ + A) := by
  have hc : cos (exitTheta M φ A y) = 1 := (sub_eq_zero.mp hΩ).symm
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp hc
  have hy : π - (y - exitAngle M A) = φ + A + exitTheta M φ A y := by
    unfold exitTheta exitCoord exitShift
    ring
  rw [exitN, mul_zero, zero_div, add_zero, ← cos_pi_sub, hy, ← hn, cos_add_int_mul_two_pi]

theorem T_lt_of_exitCandidate_stationary (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M))
    (hy : IsExitMin P φ u A y) (hd : HasDerivAt (fun a => exitCandidate P φ u a y) 0 A) :
    T M < y := by
  by_contra! h
  have hs := middle_sin_pos (Ioo_subset_Icc_self hA)
  have hj := sub_pos.mpr (exitSlope_lt_one (Ioo_subset_Ico_self hA))
  have hφ := (abs_nonneg u).trans_lt hu
  have hn := (exitMinimum_incident_signs P hu hA hy).1
  rw [G_left_deriv_zero P h] at hn
  have hz := (exitCandidate_fixed_y_hasDerivAt P φ u y 0 hA).unique hd
  rw [exitCandidateA, exitH, exitH₀, G_zero P h, mul_zero, mul_zero, sub_self, mul_zero,
    zero_sub, neg_div, neg_add_eq_zero] at hz
  have ho : 0 ≤ exitOmega M φ A y := sub_nonneg.mpr (cos_le_one _)
  have hl := div_nonneg (mul_nonneg (mul_nonneg (C_pos M).le ho) hφ.le) (sq_nonneg (sin A))
  have hr := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos (C_pos M) hj).le (sub_nonpos.mpr hn)) hs.le
  have he := le_antisymm (hz.trans_le hr) hl
  have he' := hz.symm.trans he
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hs.ne'), mul_eq_zero_iff_right hφ.ne',
    mul_eq_zero_iff_left (C_pos M).ne'] at he
  rw [div_eq_zero_iff, or_iff_left hs.ne', mul_eq_zero_iff_left (mul_pos (C_pos M) hj).ne',
    sub_eq_zero, exitN_zero_of_exitOmega_eq_zero he, ← sub_eq_zero.mp he, mul_one] at he'
  exact (trialHeight_strict_bounds hu hs).1.ne he'

end

end DelaunayDirect.MediumAngles
