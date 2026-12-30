module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Real Set

def φ (t : ℝ) : ℝ := 2 * arctan (2 * t - 1) + π / 2
def lam (t : ℝ) : ℝ := (1 - t) ^ 2 + t ^ 2
def w (t : ℝ) : ℝ := t * (1 - t)
def l (t : ℝ) : ℝ := 2 * w t / lam t
def c (t : ℝ) : ℝ := (1 - 2 * t) / lam t

variable {t θ : ℝ}

theorem φ_eq (ht : t < 1) : φ t = 2 * arctan (t / (1 - t)) := by
  have h := arctan_add (show (2 * t - 1) * 1 < 1 by linarith)
  rw [arctan_one, show 2 * t - 1 + 1 = 2 * t by ring,
    show 1 - (2 * t - 1) * 1 = 2 * (1 - t) by ring, mul_div_mul_left _ _ two_ne_zero] at h
  rw [φ, ← h]
  ring

theorem half_le_lam (t : ℝ) : 1 / 2 ≤ lam t := by
  unfold lam
  nlinarith [sq_nonneg (2 * t - 1)]

theorem lam_pos (t : ℝ) : 0 < lam t := lt_of_lt_of_le (by norm_num) (half_le_lam t)

private theorem denom (t : ℝ) : 1 + (2 * t - 1) ^ 2 = 2 * lam t := by unfold lam; ring

theorem sin_φ (t : ℝ) : sin (φ t) = l t := by
  rw [φ, sin_add_pi_div_two, cos_two_mul, cos_sq_arctan, denom, l]
  have := lam_pos t
  field_simp
  unfold lam w
  ring

theorem cos_φ (t : ℝ) : cos (φ t) = c t := by
  rw [φ, cos_add_pi_div_two, sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
    mul_div_cancel_left₀ _ two_ne_zero, tan_arctan, denom, mul_div_mul_left _ _ two_ne_zero, c]
  ring

theorem abs_l_le (t : ℝ) : |l t| ≤ 1 := by rw [← sin_φ]; exact abs_sin_le_one _
theorem abs_c_le (t : ℝ) : |c t| ≤ 1 := by rw [← cos_φ]; exact abs_cos_le_one _

theorem w_nonneg (ht : t ∈ Icc 0 1) : 0 ≤ w t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)

theorem w_le_quarter (t : ℝ) : w t ≤ 1 / 4 := by
  unfold w
  nlinarith [sq_nonneg (2 * t - 1)]

theorem l_nonneg (ht : t ∈ Icc 0 1) : 0 ≤ l t :=
  div_nonneg (mul_nonneg zero_le_two (w_nonneg ht)) (lam_pos t).le

theorem hasDerivAt_w (t : ℝ) : HasDerivAt w (1 - 2 * t) t := by
  have h := hasDerivAt_id' t
  exact (h.mul (h.const_sub 1)).congr_deriv (by ring)

theorem hasDerivAt_φ (t : ℝ) : HasDerivAt φ (2 / lam t) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).sub_const 1).arctan
  refine ((h.const_mul 2).add_const (π / 2)).congr_deriv ?_
  rw [denom]
  ring

theorem hasDerivAt_l (t : ℝ) : HasDerivAt l (c t * (2 / lam t)) t := by
  simpa only [sin_φ, cos_φ] using (hasDerivAt_φ t).sin

theorem hasDerivAt_c (t : ℝ) : HasDerivAt c (-l t * (2 / lam t)) t := by
  simpa only [sin_φ, cos_φ] using (hasDerivAt_φ t).cos

theorem abs_deriv_φ_le (t : ℝ) : |deriv φ t| ≤ 4 := by
  rw [(hasDerivAt_φ t).deriv, abs_of_pos (div_pos zero_lt_two (lam_pos t)),
    div_le_iff₀ (lam_pos t)]
  linarith [half_le_lam t]

theorem abs_deriv_l_le (t : ℝ) : |deriv l t| ≤ 4 := by
  rw [(hasDerivAt_l t).deriv, abs_mul, ← (hasDerivAt_φ t).deriv]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_c_le t)).trans (abs_deriv_φ_le t)

theorem abs_deriv_c_le (t : ℝ) : |deriv c t| ≤ 4 := by
  rw [(hasDerivAt_c t).deriv, abs_mul, abs_neg, ← (hasDerivAt_φ t).deriv]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_l_le t)).trans (abs_deriv_φ_le t)

end DelaunayDirect.WeakPrice.IntegratedErrors
