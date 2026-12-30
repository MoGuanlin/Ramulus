import DelaunayDirect.MediumAngles.ExitOrder
import DelaunayDirect.MediumAngles.ExitGap

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {A r φ u : ℝ}

theorem sin_mul_cot_T_sub (hA : A ∈ Icc (T M) (F M)) :
    sin A * (cot (T M) - cot A) = sin (A - T M) / M.a0 := by
  have hs := (middle_sin_pos hA).ne'
  have ht := (middle_sin_pos (left_mem_Icc.mpr (T_lt_F M).le)).ne'
  rw [← sin_T M, cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_sub]
  field_simp

theorem tiltI_sub_exitCandidate (φ u r : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    sin A * (tiltI M.C_circ φ u (φ - r) (T M) (k P r (T M)) -
      exitCandidate P φ u A (exitCoord M A r)) =
      2 * sin A * (B P r - exitRatio M A * G P (exitCoord M A r)) +
        rawLoss M.C_circ φ r * sin (A - T M) / M.a0 := by
  have ht := (middle_sin_pos (left_mem_Icc.mpr (T_lt_F M).le)).ne'
  rw [tiltI_raw P φ u r ht, exitCandidate_coord P φ u r hA, exitD_eq,
    show sin (r - φ) = -sin (φ - r) by rw [← sin_neg, neg_sub],
    mul_div_assoc, ← sin_mul_cot_T_sub hA]
  ring

theorem exitCoord_lt_upper (hA : A ∈ Icc (T M) (F M)) (hr : 0 ≤ r) :
    exitCoord M A r < π - exitAngle M A :=
  (sub_le_sub_right (sub_le_self π hr) _).trans_lt (sub_lt_sub_left (exitAngle_lt_shift hA) π)

theorem max_exitCoord_mem (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M)) :
    max (exitCoord M A r) (exitAngle M A) ∈ exitInterval M A :=
  ⟨le_max_right .., max_le (exitCoord_lt_upper hA (middle_subset_open M hr).1.le).le
    (exitAngle_lt_pi_sub hA).le⟩

theorem exitCoord_eq_sub (M : MatchingRootBounds) (A r : ℝ) :
    exitCoord M A r = exitAngle M A - (A + r - π) := by
  unfold exitCoord exitShift
  ring

theorem exitCoord_lt_iff (M : MatchingRootBounds) (A r : ℝ) :
    exitCoord M A r < exitAngle M A ↔ 0 < A + r - π := by
  rw [exitCoord_eq_sub, sub_lt_self_iff]

def cutRho (A r : ℝ) : ℝ := (A + r - π) / 2

def cutEta (φ A : ℝ) : ℝ := φ + A - π

theorem two_cutRho (A r : ℝ) : 2 * cutRho A r = A + r - π :=
  mul_div_cancel₀ _ two_ne_zero

theorem cutTilt_eq (φ A r : ℝ) : φ - r = cutEta φ A - 2 * cutRho A r := by
  rw [two_cutRho, cutEta]
  ring

theorem cutTime_mem (hA : A ∈ Icc (T M) (F M)) : A - T M ∈ Icc 0 (2 * M.a0) :=
  ⟨sub_nonneg.mpr hA.1, (sub_le_sub_right hA.2 _).trans_eq (F_sub_T M)⟩

theorem cutExcess_le (A : ℝ) (hr : r ∈ Icc (T M) (F M)) : A + r - π ≤ A - T M := by
  have hu : r ≤ π - T M := hr.2
  linarith only [hu]

theorem cutRho_mem (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hz : 0 < A + r - π) : cutRho A r ∈ Ioc 0 M.a0 := by
  have hu := (cutExcess_le A hr).trans (cutTime_mem hA).2
  rw [← two_cutRho] at hz hu
  constructor <;> linarith only [hz, hu]

theorem cutEta_mem (hA : A ∈ Icc (T M) (F M)) (hφ : φ ∈ Icc 0 π) :
    cutEta φ A ∈ Icc (-(F M)) (F M) := by
  unfold cutEta F
  constructor <;> linarith only [hA.1, show A ≤ π - T M from hA.2, hφ.1, hφ.2]

theorem cutRho_sub_eta_mem (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hφ : φ ∈ Icc 0 π) : cutRho A r - cutEta φ A ∈ Icc (-(F M)) (F M) := by
  unfold cutRho cutEta F
  constructor <;> linarith only [hA.1, show A ≤ π - T M from hA.2, hr.1,
    show r ≤ π - T M from hr.2, hφ.1, hφ.2]

theorem neg_cos_cutEta_le (hA : A ∈ Icc (T M) (F M)) (hu : |u| ≤ sin φ) :
    -cos (cutEta φ A) ≤ trialHeight φ u A := by
  rw [cutEta, cos_sub_pi, neg_neg]
  exact (trialHeight_bounds hu (middle_sin_pos hA).le).1

def cutClipCost (C h ρ η : ℝ) : ℝ := -2 * C * sin ρ * (cos ρ + h * cos (ρ - η))

theorem k_of_le_T {y : ℝ} (hy : y ≤ T M) (t : ℝ) :
    k P y t = P_pi2 - t - sin t - M.C_circ * sin (y - t) := by
  rw [← untiltedK_saturation, untiltedK, G_zero P hy, one_mul, mul_zero, add_zero]

theorem exitCandidate_scaled_sub (φ u y y' : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    sin A * (exitCandidate P φ u A y - exitCandidate P φ u A y') =
      exitCost P φ u A y - exitCost P φ u A y' := by
  rw [exitCandidate, exitCandidate, ← sub_div, mul_div_cancel₀ _ (middle_sin_pos hA).ne',
    add_sub_add_left_eq_sub]

private theorem cut_sine_sub (ρ η : ℝ) :
    sin (-η) - sin (2 * ρ - η) = -(2 * sin ρ * cos (ρ - η)) := by
  rw [sin_sub_sin, show (-η - (2 * ρ - η)) / 2 = -ρ by ring,
    show (-η + (2 * ρ - η)) / 2 = ρ - η by ring, sin_neg]
  ring

theorem exitCandidate_sub_coord (φ u : ℝ) (hA : A ∈ Icc (T M) (F M))
    (hy : exitCoord M A r ≤ exitAngle M A) :
    sin A * (exitCandidate P φ u A (exitAngle M A) -
      exitCandidate P φ u A (exitCoord M A r)) =
      cutClipCost M.C_circ (trialHeight φ u A) (cutRho A r) (cutEta φ A) := by
  have hf := (exitAngle_mem hA).2
  have hd : exitCoord M A r - exitAngle M A = -(2 * cutRho A r) := by
    rw [exitCoord_eq_sub, two_cutRho]
    ring
  have hψf : exitOrientation M φ A - exitAngle M A = -cutEta φ A := by
    unfold exitOrientation cutEta
    ring
  have hψy : exitOrientation M φ A - exitCoord M A r = 2 * cutRho A r - cutEta φ A := by
    rw [exitOrientation_sub, exitCoord_involutive M A r, ← neg_sub φ r, cutTilt_eq]
    ring
  rw [exitCandidate_scaled_sub P _ _ _ _ hA, exitCost, exitCost, add_sub_add_comm,
    ← mul_sub, hψf, hψy, cut_sine_sub, k_of_le_T P hf, k_of_le_T P (hy.trans hf),
    sub_self, sin_zero, hd, sin_neg, sin_two_mul, cutClipCost]
  ring

theorem exitCandidate_clip_cost (φ u r : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    sin A * (exitCandidate P φ u A (max (exitCoord M A r) (exitAngle M A)) -
      exitCandidate P φ u A (exitCoord M A r)) =
      if 0 < A + r - π then
        cutClipCost M.C_circ (trialHeight φ u A) (cutRho A r) (cutEta φ A)
      else 0 := by
  by_cases hz : 0 < A + r - π
  · have hy := ((exitCoord_lt_iff M A r).mpr hz).le
    rw [ite_eq_left hz, max_eq_right hy, exitCandidate_sub_coord P φ u hA hy]
  have hy := le_of_not_gt (mt (exitCoord_lt_iff M A r).mp hz)
  rw [ite_eq_right hz, max_eq_left hy, sub_self, mul_zero]

theorem tiltI_sub_clipped_exitCandidate (φ u r : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    sin A * (tiltI M.C_circ φ u (φ - r) (T M) (k P r (T M)) -
      exitCandidate P φ u A (max (exitCoord M A r) (exitAngle M A))) =
      2 * sin A * (B P r - exitRatio M A * G P (exitCoord M A r)) +
        rawLoss M.C_circ φ r * sin (A - T M) / M.a0 -
        (if 0 < A + r - π then
          cutClipCost M.C_circ (trialHeight φ u A) (cutRho A r) (cutEta φ A)
        else 0) := by
  rw [← tiltI_sub_exitCandidate P φ u r hA, ← exitCandidate_clip_cost P φ u r hA,
    ← mul_sub, sub_sub_sub_cancel_right]

end

end DelaunayDirect.MediumAngles
