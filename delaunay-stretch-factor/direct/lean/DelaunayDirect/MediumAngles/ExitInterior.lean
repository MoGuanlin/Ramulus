import DelaunayDirect.MediumAngles.ExitExtrema
import DelaunayDirect.MediumAngles.EndTilt

namespace DelaunayDirect.MediumAngles

open Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u A y : ℝ}

theorem trialHeight_strict_bounds (hu : |u| < sin φ) (hs : 0 < sin A) :
    cos (φ + A) < trialHeight φ u A ∧ trialHeight φ u A < cos (φ - A) := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hu
  rw [trialHeight, cos_add, cos_sub]
  constructor <;> linarith only [mul_lt_mul_of_pos_left hl hs, mul_lt_mul_of_pos_left hr hs]

theorem abs_trialHeight_lt (hu : |u| < sin φ) (hs : 0 < sin A) : |trialHeight φ u A| < 1 := by
  obtain ⟨hl, hr⟩ := trialHeight_strict_bounds hu hs
  exact abs_lt.mpr ⟨(neg_one_le_cos _).trans_lt hl, hr.trans_le (cos_le_one _)⟩

theorem trialHeight_mul_cos_lt_one (hu : |u| < sin φ) (hs : 0 < sin A) (θ : ℝ) :
    trialHeight φ u A * cos θ < 1 := by
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)).trans_lt
    (abs_trialHeight_lt hu hs)

theorem exitCost_eq_endCost (φ u A : ℝ) :
    exitCost P φ u A =
      endCost P (exitOrientation M φ A) (exitAngle M A) (-trialHeight φ u A) := by
  funext y
  simp only [exitCost, endCost, mul_neg, neg_mul, sub_neg_eq_add]

def exitCosSlope (h δ w : ℝ) : ℝ := -cos w + h * cos (δ + w)

theorem cos_exitOrientation_sub (M : MatchingRootBounds) (φ A y : ℝ) :
    cos (exitOrientation M φ A - y) = -cos (φ + A + (y - exitAngle M A)) := by
  rw [show exitOrientation M φ A - y = π - (φ + A + (y - exitAngle M A)) by
    unfold exitOrientation
    ring, cos_pi_sub]

theorem exitCost_left_deriv (φ u A : ℝ) (hy : y ≤ T M) :
    HasDerivWithinAt (exitCost P φ u A)
      (M.C_circ * exitCosSlope (trialHeight φ u A) (φ + A) (y - exitAngle M A)) (Iic (T M)) y := by
  rw [exitCost_eq_endCost]
  have hd := endCost_left_deriv P (exitOrientation M φ A) (exitAngle M A) (-trialHeight φ u A) hy
  rw [cos_exitOrientation_sub, neg_mul_neg] at hd
  exact hd

theorem exitCost_hasDerivAt_f (φ u : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    HasDerivAt (exitCost P φ u A)
      (M.C_circ * (-1 + trialHeight φ u A * cos (φ + A))) (exitAngle M A) := by
  have hf := exitAngle_lt_T (Ioo_subset_Ico_self hA)
  have hd := (exitCost_left_deriv P φ u A hf.le).hasDerivAt (Iic_mem_nhds hf)
  rwa [exitCosSlope, sub_self, cos_zero, add_zero] at hd

theorem exitCost_hasDerivAt_pi_sub (φ u : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    HasDerivAt (exitCost P φ u A)
      (M.C_circ * (1 - trialHeight φ u A * cos (exitOrientation M φ A - π + exitAngle M A)))
      (π - exitAngle M A) := by
  have hf : F M < π - exitAngle M A := sub_lt_sub_left (exitAngle_lt_T (Ioo_subset_Ico_self hA)) π
  rw [exitCost_eq_endCost]
  have hd := (endCost_right_deriv P (exitOrientation M φ A) (exitAngle M A)
    (-trialHeight φ u A) hf.le).hasDerivAt (Ici_mem_nhds hf)
  rwa [sub_add_cancel, cos_pi, neg_neg, sub_sub_eq_add_sub, add_sub_right_comm,
    neg_mul, ← sub_eq_add_neg] at hd

theorem exitCost_endpoint_signs (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M)) :
    deriv (exitCost P φ u A) (exitAngle M A) < 0 ∧
      0 < deriv (exitCost P φ u A) (π - exitAngle M A) := by
  have hh := trialHeight_mul_cos_lt_one hu (middle_sin_pos (Ioo_subset_Icc_self hA))
  rw [(exitCost_hasDerivAt_f P φ u hA).deriv, (exitCost_hasDerivAt_pi_sub P φ u hA).deriv]
  exact ⟨mul_neg_of_pos_of_neg (C_pos M) (by linarith only [hh (φ + A)]),
    mul_pos (C_pos M) (sub_pos.mpr (hh _))⟩

theorem exitCost_isMinOn (hA : A ∈ Icc (T M) (F M))
    (he : exitCost P φ u A y = exitMinimum P φ u A) :
    IsMinOn (exitCost P φ u A) (exitInterval M A) y := by
  intro z hz
  exact he.trans_le ((exitMinimum_isLeast P φ u hA).2 (mem_image_of_mem _ hz))

theorem exitMinimum_interior (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M))
    (hy : y ∈ exitInterval M A) (he : exitCost P φ u A y = exitMinimum P φ u A) :
    y ∈ Ioo (exitAngle M A) (π - exitAngle M A) := by
  have hm := exitCost_isMinOn P (Ioo_subset_Icc_self hA) he
  have hw := exitAngle_lt_pi_sub (Ioo_subset_Icc_self hA)
  obtain ⟨hl, hr⟩ := exitCost_endpoint_signs P hu hA
  refine ⟨hy.1.lt_of_ne ?_, hy.2.lt_of_ne ?_⟩
  · rintro rfl
    exact hl.not_ge (right_deriv_nonneg_at_min hw hm
      (differentiableAt_of_deriv_ne_zero hl.ne).hasDerivAt.hasDerivWithinAt)
  · rintro rfl
    exact hr.not_ge (left_deriv_nonpos_at_min ⟨hw, le_rfl⟩ hm
      (differentiableAt_of_deriv_ne_zero hr.ne').hasDerivAt.hasDerivWithinAt)

theorem exitMinimum_attained_interior (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M)) :
    ∃ y ∈ Ioo (exitAngle M A) (π - exitAngle M A), exitCost P φ u A y = exitMinimum P φ u A := by
  obtain ⟨y, hy, he⟩ := (exitMinimum_isLeast P φ u (Ioo_subset_Icc_self hA)).1
  exact ⟨y, exitMinimum_interior P hu hA hy he, he⟩

theorem exitCosSlope_div_sin_hasDerivAt (h δ : ℝ) {w : ℝ} (hs : sin w ≠ 0) :
    HasDerivAt (fun v => exitCosSlope h δ v / sin v) ((1 - h * cos δ) / sin w ^ 2) w := by
  have hn := (hasDerivAt_cos w).neg.fun_add (((hasDerivAt_id' w).const_add δ).cos.const_mul h)
  refine (hn.fun_div (hasDerivAt_sin w) hs).congr_deriv ?_
  apply congrArg (· / sin w ^ 2)
  have hc : cos δ = cos (δ + w) * cos w + sin (δ + w) * sin w := by
    rw [← cos_sub, add_sub_cancel_right]
  rw [Pi.neg_apply, hc]
  linarith only [sin_sq_add_cos_sq w]

def exitLeftRatio (M : MatchingRootBounds) (φ u A y : ℝ) : ℝ :=
  exitCosSlope (trialHeight φ u A) (φ + A) (y - exitAngle M A) / sin (y - exitAngle M A)

theorem exitCost_deriv_div_eq_leftRatio (φ u A : ℝ) (hy : y < T M) :
    deriv (exitCost P φ u A) y / M.C_circ / sin (y - exitAngle M A) =
      exitLeftRatio M φ u A y := by
  have hd := (exitCost_left_deriv P φ u A hy.le).hasDerivAt (Iic_mem_nhds hy)
  rw [hd.deriv, mul_div_cancel_left₀ _ (C_pos M).ne', exitLeftRatio]

theorem exitLeft_sin_pos (hA : A ∈ Icc (T M) (F M)) (hy : y ∈ Ioc (exitAngle M A) (T M)) :
    0 < sin (y - exitAngle M A) :=
  sin_pos_of_pos_of_lt_pi (sub_pos.mpr hy.1)
    ((sub_lt_self y (exitAngle_mem hA).1).trans_le (hy.2.trans ((T_lt_F M).le.trans (F_mem M).2)))

theorem exitLeftRatio_hasDerivAt (φ u : ℝ) (hA : A ∈ Icc (T M) (F M))
    (hy : y ∈ Ioc (exitAngle M A) (T M)) :
    HasDerivAt (exitLeftRatio M φ u A)
      ((1 - trialHeight φ u A * cos (φ + A)) / sin (y - exitAngle M A) ^ 2) y := by
  have hd := exitCosSlope_div_sin_hasDerivAt (trialHeight φ u A) (φ + A) (exitLeft_sin_pos hA hy).ne'
  exact (hd.comp y ((hasDerivAt_id' y).sub_const (exitAngle M A))).congr_deriv (mul_one _)

theorem exitLeftRatio_slope_pos (hu : |u| < sin φ) (hA : A ∈ Icc (T M) (F M))
    (hy : y ∈ Ioc (exitAngle M A) (T M)) :
    0 < (1 - trialHeight φ u A * cos (φ + A)) / sin (y - exitAngle M A) ^ 2 :=
  div_pos (sub_pos.mpr (trialHeight_mul_cos_lt_one hu (middle_sin_pos hA) _))
    (pow_pos (exitLeft_sin_pos hA hy) _)

theorem exitLeftRatio_strictMono (hu : |u| < sin φ) (hA : A ∈ Icc (T M) (F M)) :
    StrictMonoOn (exitLeftRatio M φ u A) (Ioc (exitAngle M A) (T M)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc ..)
    (f' := fun y => (1 - trialHeight φ u A * cos (φ + A)) / sin (y - exitAngle M A) ^ 2)
    (fun _ hy => (exitLeftRatio_hasDerivAt φ u hA hy).continuousAt.continuousWithinAt)
    (fun _ hy => (exitLeftRatio_hasDerivAt φ u hA (interior_subset hy)).hasDerivWithinAt)
    (fun _ hy => exitLeftRatio_slope_pos hu hA (interior_subset hy))

theorem exitCost_left_normalized_hasDerivAt (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M))
    (hy : y ∈ Ioo (exitAngle M A) (T M)) :
    let m := (1 - trialHeight φ u A * cos (φ + A)) / sin (y - exitAngle M A) ^ 2
    HasDerivAt (fun z => deriv (exitCost P φ u A) z / M.C_circ / sin (z - exitAngle M A)) m y ∧
      0 < m := by
  have hm := Ioo_subset_Icc_self hA
  have hc := Ioo_subset_Ioc_self hy
  refine ⟨(exitLeftRatio_hasDerivAt φ u hm hc).congr_of_eventuallyEq ?_,
    exitLeftRatio_slope_pos hu hm hc⟩
  filter_upwards [Iio_mem_nhds hy.2] with z hz
  exact exitCost_deriv_div_eq_leftRatio P φ u A hz

theorem exitCost_left_normalized_strictMono (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M)) :
    StrictMonoOn (fun y => deriv (exitCost P φ u A) y / M.C_circ / sin (y - exitAngle M A))
      (Ioo (exitAngle M A) (T M)) := by
  intro x hx y hy hxy
  dsimp only
  rw [exitCost_deriv_div_eq_leftRatio P φ u A hx.2, exitCost_deriv_div_eq_leftRatio P φ u A hy.2]
  exact exitLeftRatio_strictMono hu (Ioo_subset_Icc_self hA)
    (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hy) hxy

end

end DelaunayDirect.MediumAngles
