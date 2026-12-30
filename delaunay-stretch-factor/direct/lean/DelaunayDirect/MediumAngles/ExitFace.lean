import DelaunayDirect.MediumAngles.ExitEnvelope
import DelaunayDirect.MediumAngles.ExitStationarity
import DelaunayDirect.MediumAngles.ExitSupport

namespace DelaunayDirect.MediumAngles

open Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u t A y g α h : ℝ}

def exitLφ (M : MatchingRootBounds) (φ u A y : ℝ) : ℝ :=
  M.C_circ / sin A * (cos A * (cos φ - sin φ * sin (exitTheta M φ A y)) -
    trialHeight φ u A * cos (exitTheta M φ A y))

def exitLu (M : MatchingRootBounds) (φ A y : ℝ) : ℝ :=
  M.C_circ * sin (exitTheta M φ A y)

theorem exitCandidate_params_hasDerivAt (y : ℝ) (hA : A ∈ Icc (T M) (F M))
    {v w : ℝ → ℝ} {dv dw : ℝ} (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun x => exitCandidate P (v x) (w x) A y)
      (exitLφ M (v t) (w t) A y * dv + exitLu M (v t) A y * dw) t := by
  simp only [exitCandidate, exitCost, exitOrientation_sub]
  have hn := (hv.sin.const_mul (M.C_circ * cos A)).const_add (A - DirectModel.P_pi2)
  have hh := (hv.cos.const_mul (cos A)).fun_add (hw.const_mul (sin A))
  have hθ := (hv.const_sub (exitCoord M A y)).sin
  have hc := ((hh.const_mul M.C_circ).fun_mul hθ).const_add (k P y (exitAngle M A))
  refine ((hn.fun_add hc).div_const (sin A)).congr_deriv ?_
  unfold exitLφ exitLu exitTheta trialHeight
  field_simp [(middle_sin_pos hA).ne']
  ring

theorem exitL_params_hasDerivAt (U : UniqueSign P) {v w : ℝ → ℝ} {dv dw : ℝ}
    (hu : |w t| < sin (v t)) (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P (v t) (w t) A y)
    (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun x => exitL P (v x) (w x) A)
      (exitLφ M (v t) (w t) A y * dv + exitLu M (v t) A y * dw) t :=
  (exitL_hasDerivAt_iff_candidate P U (a := fun _ => A) hu hA hy (differentiableAt_const _)
    hv.differentiableAt hw.differentiableAt).mpr
      (exitCandidate_params_hasDerivAt P y (Ioo_subset_Icc_self hA) hv hw)

theorem exitL_hasDerivAt_φ (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P φ u A y) :
    HasDerivAt (fun x => exitL P x u A) (exitLφ M φ u A y) φ := by
  simpa using exitL_params_hasDerivAt P U (v := id) (w := fun _ => u) (t := φ)
    hu hA hy (hasDerivAt_id φ) (hasDerivAt_const φ u)

theorem exitL_hasDerivAt_u (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P φ u A y) :
    HasDerivAt (fun x => exitL P φ x A) (exitLu M φ A y) u := by
  simpa using exitL_params_hasDerivAt P U (v := fun _ => φ) (w := id) (t := u)
    hu hA hy (hasDerivAt_const u φ) (hasDerivAt_id u)

def exitDR (M : MatchingRootBounds) (A r g : ℝ) : ℝ :=
  M.C_circ * sin r - 2 * exitRatio M A * g

theorem IsExitSlope.exitFormula_r_zero {P : ProfileBounds M}
    (hg : IsExitSlope P φ u A y g) (hA : A ∈ Icc (T M) (F M)) :
    exitDR M A (exitCoord M A y) g + M.C_circ * sin (exitTheta M φ A y) * sin φ * cot A +
      M.C_circ * u * cos (exitTheta M φ A y) = 0 := by
  have hr := exitFormula_r φ u y g hA
  rwa [hg.stationary, sub_self, mul_zero, zero_div, neg_zero] at hr

theorem exitLφ_eq_fixed_theta (hA : A ∈ Icc (T M) (F M)) (hg : IsExitSlope P φ u A y g) :
    exitLφ M φ u A y = exitDR M A (exitCoord M A y) g +
      M.C_circ * exitOmega M φ A y * cos φ * cot A := by
  have hr := hg.exitFormula_r_zero hA
  rw [← eq_neg_iff_add_eq_zero, ← eq_sub_iff_add_eq] at hr
  rw [hr, exitLφ, exitOmega, trialHeight, cot_eq_cos_div_sin]
  field_simp [(middle_sin_pos hA).ne']
  ring

theorem exitFormula_fixed_theta (M : MatchingRootBounds) (φ u A : ℝ)
    {W : ℝ → ℝ} (hd : HasDerivAt W g y) :
    let θ := exitTheta M φ A y
    HasDerivAt (fun x => exitFormula M x u A (θ + x) (W (exitCoord M A (θ + x))))
      (exitDR M A (exitCoord M A y) g + M.C_circ * exitOmega M φ A y * cos φ * cot A) φ := by
  let θ := exitTheta M φ A y
  have hr := (hasDerivAt_id' φ).const_add θ
  have he : θ + φ = exitCoord M A y := sub_add_cancel _ _
  have hy := (hr.const_sub π).sub_const (exitShift M A)
  have hw := hd.comp_of_eq φ hy (by rw [he]; exact (exitCoord_involutive M A y).symm)
  have hD := ((hr.cos.const_mul M.C_circ).const_sub 1).fun_add (hw.const_mul (2 * exitRatio M A))
  have hΩ := ((hasDerivAt_sin φ).const_mul (M.C_circ * (1 - cos θ))).mul_const (cot A)
  simp only [exitFormula, add_sub_cancel_right]
  refine ((hD.fun_add hΩ).add_const (M.C_circ * u * sin θ)).congr_deriv ?_
  rw [he, exitDR, exitOmega]
  dsimp only [θ]
  ring

theorem exitFormula_fixed_theta_affine (hA : A ∈ Icc (T M) (F M))
    (hg : IsExitSlope P φ u A y g) :
    let θ := exitTheta M φ A y
    HasDerivAt (fun x => exitFormula M x u A (θ + x)
      (G P y + g * (exitCoord M A (θ + x) - y))) (exitLφ M φ u A y) φ := by
  have hd := (((hasDerivAt_id' y).sub_const y).const_mul g).const_add (G P y)
  rw [mul_one] at hd
  have hs := exitFormula_fixed_theta M φ u A hd
  exact hs.congr_deriv (exitLφ_eq_fixed_theta P hA hg).symm

def exitZ (φ t A : ℝ) : ℝ :=
  (sin t + cos t * cot A) * sin φ + cos t * sin (A - t) / sin A * cos φ

def exitE₀ (t A y g : ℝ) : ℝ :=
  -(1 - cos t) * (1 + M.C_circ * cos (exitCoord M A y + t)) +
    2 * cos t * exitRatio M A * (G P y + sin t * g)

def exitE (φ t A y g : ℝ) : ℝ :=
  exitE₀ P t A y g + M.C_circ * exitOmega M φ A y * exitZ φ t A

theorem exitZ_eq (φ t : ℝ) (hs : sin A ≠ 0) :
    exitZ φ t A = (sin t + cos t * cot A) * sin φ +
      (cos t ^ 2 - sin t * cos t * cot A) * cos φ := by
  rw [exitZ, sin_sub, cot_eq_cos_div_sin]
  field_simp

theorem exitE₀_eq (t A y g : ℝ) :
    let r := exitCoord M A y
    exitE₀ P t A y g = -1 + M.C_circ * (cos t ^ 2 * cos r + sin t * sin r) +
      cos t * exitD P A r - sin t * cos t * exitDR M A r g := by
  dsimp only
  rw [exitE₀, cos_add, exitD_eq, exitCoord_involutive M A y, exitDR]
  ring

private theorem faceE_fixed_theta (C t φ u r d d' : ℝ) (hs : sin A ≠ 0) :
    let θ := r - φ
    let Ω := 1 - cos θ
    faceE C t φ u (d + C * Ω * sin φ * cot A + C * u * sin θ)
        (d' + C * Ω * cos φ * cot A) (C * sin θ) =
      (-1 + C * (cos t ^ 2 * cos r + sin t * sin r) + cos t * d - sin t * cos t * d') +
        C * Ω * exitZ φ t A := by
  have hc : cos r = cos (r - φ) * cos φ - sin (r - φ) * sin φ := by
    rw [← cos_add, sub_add_cancel]
  have hs' : sin r = sin (r - φ) * cos φ + cos (r - φ) * sin φ := by
    rw [← sin_add, sub_add_cancel]
  dsimp only
  rw [faceE, faceJ, hc, hs', exitZ_eq φ t hs]
  ring

theorem faceE_exitL (t : ℝ) (hA : A ∈ Icc (T M) (F M))
    (hy : IsExitMin P φ u A y) (hg : IsExitSlope P φ u A y g) :
    faceE M.C_circ t φ u (exitL P φ u A) (exitLφ M φ u A y) (exitLu M φ A y) =
      exitE P φ t A y g := by
  rw [← (exitCandidate_eq_exitL_iff P φ u y hA).mpr hy.2, exitCandidate_eq P φ u y hA,
    exitLφ_eq_fixed_theta P hA hg, exitE, exitE₀_eq]
  exact faceE_fixed_theta M.C_circ t φ u (exitCoord M A y) (exitD P A (exitCoord M A y))
    (exitDR M A (exitCoord M A y) g) (middle_sin_pos hA).ne'

theorem exitK_face_hasDerivAt (U : UniqueSign P) (hs : sin t ≠ 0)
    (hu : |trialU (facePoint α h t)| < sin (α - sin t)) (hA : A ∈ Ioo (T M) (F M))
    (hy : IsExitMin P (α - sin t) (trialU (facePoint α h t)) A y)
    (hg : IsExitSlope P (α - sin t) (trialU (facePoint α h t)) A y g) :
    HasDerivAt (fun w => exitK P A (facePoint α h w)) (exitE P (α - sin t) t A y g) t := by
  have hv := exitL_params_hasDerivAt P U (v := fun w => α - sin w)
    (w := fun w => trialU (facePoint α h w)) (t := t) hu hA hy
    ((hasDerivAt_sin t).const_sub α) (trialU_face_hasDerivAt α h hs)
  have hd := priceK_face_hasDerivAt_of_path M.C_circ α h hs (V := fun φ u => exitL P φ u A) hv
  exact hd.congr_deriv (faceE_exitL P t (Ioo_subset_Icc_self hA) hy hg)

end

end DelaunayDirect.MediumAngles
