import DelaunayDirect.MediumAngles.ExitInterior

namespace DelaunayDirect.MediumAngles

open Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u A y : ℝ}

theorem exitRight_sin_pos (hA : A ∈ Icc (T M) (F M)) (hy : y ∈ Ico (T M) (π - exitAngle M A)) :
    0 < sin (y + exitAngle M A) :=
  sin_pos_of_pos_of_lt_pi (add_pos ((T_acute M).1.trans_le hy.1) (exitAngle_mem hA).1)
    (lt_sub_iff_add_lt.mp hy.2)

theorem middle_subset_exitRight (hA : A ∈ Ioo (T M) (F M)) :
    Icc (T M) (F M) ⊆ Ico (T M) (π - exitAngle M A) := by
  have hf : F M < π - exitAngle M A := sub_lt_sub_left (exitAngle_lt_T (Ioo_subset_Ico_self hA)) π
  exact fun _ hy => ⟨hy.1, hy.2.trans_lt hf⟩

def exitRightSlope (M : MatchingRootBounds) (φ u A y p : ℝ) : ℝ :=
  let f := exitAngle M A
  exitCosSlope (trialHeight φ u A) (φ + A - 2 * f) (y + f) + 2 * sin f / M.C_circ * p

def exitRightRatio (M : MatchingRootBounds) (φ u A : ℝ) (p : ℝ → ℝ) (y : ℝ) : ℝ :=
  exitRightSlope M φ u A y (p y) / sin (y + exitAngle M A)

def exitCurvature (M : MatchingRootBounds) (φ u A y p q : ℝ) : ℝ :=
  let f := exitAngle M A
  1 - trialHeight φ u A * cos (φ + A - 2 * f) +
    2 * sin f / M.C_circ * (q * sin (y + f) - p * cos (y + f))

theorem exitCost_right_deriv (φ u A : ℝ) {J : Set ℝ} {p : ℝ}
    (hp : HasDerivWithinAt (B P) p J y) :
    HasDerivWithinAt (exitCost P φ u A) (M.C_circ * exitRightSlope M φ u A y p) J y := by
  rw [exitCost_eq_endCost]
  refine (endCost_hasDerivWithinAt P (exitOrientation M φ A) (exitAngle M A)
    (-trialHeight φ u A) hp).congr_deriv ?_
  dsimp only [kR, exitRightSlope, exitCosSlope]
  rw [cos_exitOrientation_sub, show φ + A - 2 * exitAngle M A + (y + exitAngle M A) =
    φ + A + (y - exitAngle M A) by ring]
  field_simp [(C_pos M).ne']
  ring

theorem exitCost_deriv_div_eq_rightRatio (φ u A : ℝ) {p : ℝ → ℝ}
    (hp : HasDerivAt (B P) (p y) y) :
    deriv (exitCost P φ u A) y / M.C_circ / sin (y + exitAngle M A) =
      exitRightRatio M φ u A p y := by
  have hd := hasDerivWithinAt_univ.mp (exitCost_right_deriv P φ u A (hasDerivWithinAt_univ.mpr hp))
  rw [hd.deriv, mul_div_cancel_left₀ _ (C_pos M).ne', exitRightRatio]

theorem exitRightRatio_hasDerivWithinAt (φ u : ℝ) {J : Set ℝ} {p : ℝ → ℝ} {q : ℝ}
    (hs : sin (y + exitAngle M A) ≠ 0) (hp : HasDerivWithinAt p q J y) :
    HasDerivWithinAt (exitRightRatio M φ u A p)
      (exitCurvature M φ u A y (p y) q / sin (y + exitAngle M A) ^ 2) J y := by
  have hw := (hasDerivAt_id' y).add_const (exitAngle M A)
  have hc := (exitCosSlope_div_sin_hasDerivAt (trialHeight φ u A)
    (φ + A - 2 * exitAngle M A) hs).comp y hw
  have hb := (hp.fun_div hw.sin.hasDerivWithinAt hs).const_mul (2 * sin (exitAngle M A) / M.C_circ)
  unfold exitRightRatio
  simpa only [exitRightSlope, exitCurvature, add_div, mul_div_assoc,
    Function.comp_apply, mul_one] using hc.hasDerivWithinAt.fun_add hb

theorem midSlope_hasDerivWithinAt_profile (hy : y ∈ Icc (T M) P.R_zero) :
    HasDerivWithinAt (midSlope P) (deriv (deriv P.V_ext) y) (Icc (T M) P.R_zero) y :=
  (profileSlope_hasDerivAt P hy).hasDerivWithinAt.congr_of_mem
    (fun _ hz => midSlope_profile P hz.2) hy

theorem midSlope_hasDerivWithinAt_tail (hy : y ∈ Icc P.R_zero (F M)) :
    HasDerivWithinAt (midSlope P) (tailCurvature P) (Icc P.R_zero (F M)) y := by
  have hd := ((hasDerivAt_id' y).sub_const P.R_zero).const_mul (tailCurvature P)
  rw [mul_one] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (fun _ hz => midSlope_tail P hz.1) hy

theorem exitRightRatio_profile (φ u : ℝ) (hA : A ∈ Ioo (T M) (F M))
    (hy : y ∈ Icc (T M) P.R_zero) :
    HasDerivWithinAt (exitRightRatio M φ u A (midSlope P))
      (exitCurvature M φ u A y (midSlope P y) (deriv (deriv P.V_ext) y) /
        sin (y + exitAngle M A) ^ 2) (Icc (T M) P.R_zero) y := by
  have hm := middle_subset_exitRight hA (Icc_subset_Icc_right (R_mem P).2.le hy)
  exact exitRightRatio_hasDerivWithinAt φ u (exitRight_sin_pos (Ioo_subset_Icc_self hA) hm).ne'
    (midSlope_hasDerivWithinAt_profile P hy)

theorem exitRightRatio_tail (φ u : ℝ) (hA : A ∈ Ioo (T M) (F M))
    (hy : y ∈ Icc P.R_zero (F M)) :
    HasDerivWithinAt (exitRightRatio M φ u A (midSlope P))
      (exitCurvature M φ u A y (midSlope P y) (tailCurvature P) /
        sin (y + exitAngle M A) ^ 2) (Icc P.R_zero (F M)) y := by
  have hm := middle_subset_exitRight hA (Icc_subset_Icc_left (R_mem P).1.le hy)
  exact exitRightRatio_hasDerivWithinAt φ u (exitRight_sin_pos (Ioo_subset_Icc_self hA) hm).ne'
    (midSlope_hasDerivWithinAt_tail P hy)

theorem exitRightRatio_zero (φ u : ℝ) (hA : A ∈ Ioo (T M) (F M))
    (hy : y ∈ Ico (F M) (π - exitAngle M A)) :
    HasDerivWithinAt (exitRightRatio M φ u A (fun _ => 0))
      (exitCurvature M φ u A y 0 0 / sin (y + exitAngle M A) ^ 2)
      (Ico (F M) (π - exitAngle M A)) y := by
  have hs := exitRight_sin_pos (Ioo_subset_Icc_self hA) (Ico_subset_Ico_left (T_lt_F M).le hy)
  exact exitRightRatio_hasDerivWithinAt φ u hs.ne' (hasDerivWithinAt_const y _ 0)

theorem exitCost_right_normalized_within_eq (φ u : ℝ) {J : Set ℝ} {p : ℝ → ℝ} {q : ℝ}
    (hJ : UniqueDiffOn ℝ J) (hy : y ∈ J) (hs : sin (y + exitAngle M A) ≠ 0)
    (hb : ∀ z ∈ J, HasDerivWithinAt (B P) (p z) J z) (hp : HasDerivWithinAt p q J y) :
    derivWithin (fun z => derivWithin (exitCost P φ u A) J z / M.C_circ /
        sin (z + exitAngle M A)) J y * sin (y + exitAngle M A) ^ 2 =
      exitCurvature M φ u A y (p y) q := by
  have he : ∀ z ∈ J, derivWithin (exitCost P φ u A) J z / M.C_circ / sin (z + exitAngle M A) =
      exitRightRatio M φ u A p z := by
    intro z hz
    rw [(exitCost_right_deriv P φ u A (hb z hz)).derivWithin (hJ z hz),
      mul_div_cancel_left₀ _ (C_pos M).ne', exitRightRatio]
  have hd := (exitRightRatio_hasDerivWithinAt φ u hs hp).congr_of_mem he hy
  rw [hd.derivWithin (hJ y hy), div_mul_cancel₀ _ (pow_ne_zero _ hs)]

private theorem exitCost_right_normalized_of_slope (φ u : ℝ) {p : ℝ → ℝ} {q : ℝ}
    (hs : sin (y + exitAngle M A) ≠ 0) (hb : ∀ᶠ z in 𝓝 y, HasDerivAt (B P) (p z) z)
    (hp : HasDerivAt p q y) :
    HasDerivAt (fun z => deriv (exitCost P φ u A) z / M.C_circ / sin (z + exitAngle M A))
      (exitCurvature M φ u A y (deriv (B P) y) (deriv (deriv (B P)) y) /
        sin (y + exitAngle M A) ^ 2) y := by
  have he : deriv (B P) =ᶠ[𝓝 y] p := hb.mono fun _ h => h.deriv
  rw [he.eq_of_nhds, he.deriv_eq, hp.deriv]
  have hd := exitRightRatio_hasDerivWithinAt φ u hs (hasDerivWithinAt_univ.mpr hp)
  refine (hasDerivWithinAt_univ.mp hd).congr_of_eventuallyEq ?_
  filter_upwards [hb] with z hz
  exact exitCost_deriv_div_eq_rightRatio P φ u A hz

theorem exitCost_right_normalized_hasDerivAt (φ u : ℝ) (hA : A ∈ Icc (T M) (F M))
    (hy : y ∈ Ioo (T M) (π - exitAngle M A)) (hR : y ≠ P.R_zero) (hF : y ≠ F M) :
    HasDerivAt (fun z => deriv (exitCost P φ u A) z / M.C_circ / sin (z + exitAngle M A))
      (exitCurvature M φ u A y (deriv (B P) y) (deriv (deriv (B P)) y) /
        sin (y + exitAngle M A) ^ 2) y := by
  have hs := (exitRight_sin_pos hA (Ioo_subset_Ico_self hy)).ne'
  rcases lt_or_gt_of_ne hF with hm | hz
  · have hb : ∀ᶠ z in 𝓝 y, HasDerivAt (B P) (midSlope P z) z := by
      filter_upwards [Ioo_mem_nhds hy.1 hm] with z h
      exact (B_mid_hasDerivWithinAt P (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
    rcases lt_or_gt_of_ne hR with hl | hr
    · exact exitCost_right_normalized_of_slope P φ u hs hb
        ((midSlope_hasDerivWithinAt_profile P ⟨hy.1.le, hl.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hl))
    exact exitCost_right_normalized_of_slope P φ u hs hb
      ((midSlope_hasDerivWithinAt_tail P ⟨hr.le, hm.le⟩).hasDerivAt (Icc_mem_nhds hr hm))
  refine exitCost_right_normalized_of_slope P φ u hs ?_ (hasDerivAt_const y 0)
  filter_upwards [Ioi_mem_nhds hz] with z h
  exact (B_zero_hasDerivWithinAt P h.le).hasDerivAt (Ici_mem_nhds h)

theorem exitCost_right_normalized_eq (φ u : ℝ) (hA : A ∈ Icc (T M) (F M))
    (hy : y ∈ Ioo (T M) (π - exitAngle M A)) (hR : y ≠ P.R_zero) (hF : y ≠ F M) :
    deriv (fun z => deriv (exitCost P φ u A) z / M.C_circ / sin (z + exitAngle M A)) y *
        sin (y + exitAngle M A) ^ 2 =
      exitCurvature M φ u A y (deriv (B P) y) (deriv (deriv (B P)) y) := by
  rw [(exitCost_right_normalized_hasDerivAt P φ u hA hy hR hF).deriv,
    div_mul_cancel₀ _ (pow_ne_zero _ (exitRight_sin_pos hA (Ioo_subset_Ico_self hy)).ne')]

private theorem cos_mul_cos_le_sq_of_sub {x z d : ℝ} (hd : x - z = 2 * d) :
    cos x * cos z ≤ cos d ^ 2 := by
  have he := two_mul_cos_mul_cos x z
  rw [hd, cos_two_mul] at he
  linarith only [he, cos_le_one (x + z)]

theorem cos_exitShift_sq_le (hA : A ∈ Icc (T M) (F M)) :
    cos (exitShift M A) ^ 2 ≤ cos (exitAngle M A) ^ 2 := by
  have hf := (exitAngle_mem hA).1
  have hd := exitAngle_lt_shift hA
  have hP := (exitShift_lt_P hA).le
  have hc := cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (hf.trans hd).le, hP⟩
  exact pow_le_pow_left₀ hc (cos_lt_cos_of_nonneg_of_le_pi_div_two hf.le hP hd).le 2

theorem exitHeight_mul_cos_le (hu : |u| ≤ sin φ) (hA : A ∈ Icc (T M) (F M)) :
    trialHeight φ u A * cos (φ + A - 2 * exitAngle M A) ≤ cos (exitAngle M A) ^ 2 := by
  obtain ⟨hl, hr⟩ := trialHeight_bounds hu (middle_sin_pos hA).le
  rcases le_or_gt 0 (cos (φ + A - 2 * exitAngle M A)) with hc | hc
  · refine (mul_le_mul_of_nonneg_right hr hc).trans (le_trans ?_ (cos_exitShift_sq_le hA))
    rw [mul_comm]
    exact cos_mul_cos_le_sq_of_sub (by unfold exitShift; ring)
  exact (mul_le_mul_of_nonpos_right hl hc.le).trans (cos_mul_cos_le_sq_of_sub (by ring))

theorem sin_sq_le_exitCosTerm (hu : |u| ≤ sin φ) (hA : A ∈ Icc (T M) (F M)) :
    sin (exitAngle M A) ^ 2 ≤ 1 - trialHeight φ u A * cos (φ + A - 2 * exitAngle M A) := by
  rw [sin_sq]
  exact sub_le_sub_left (exitHeight_mul_cos_le hu hA) _

theorem exitCurvature_lower (hu : |u| ≤ sin φ) (hA : A ∈ Icc (T M) (F M)) (y p q : ℝ) :
    let f := exitAngle M A
    sin f ^ 2 + 2 * sin f / M.C_circ * (q * sin (y + f) - p * cos (y + f)) ≤
      exitCurvature M φ u A y p q :=
  add_le_add (sin_sq_le_exitCosTerm hu hA) le_rfl

end

end DelaunayDirect.MediumAngles
