module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section

namespace DelaunayDirect.MinimalFailure.FixedWidth
open Real

def angle (x y : ℝ) : ℝ := π / 2 - arctan (y / x)

def weight (x y : ℝ) : ℝ := x / sin (angle x y)

def centered (x y : ℝ) : ℝ := weight x y * (angle x y - π / 2)

def ordinateSlope (t : ℝ) : ℝ := cos t * (t - π / 2) - sin t

variable {x w t : ℝ}

theorem angle_mem (x y : ℝ) : angle x y ∈ Set.Ioo 0 π := by
  obtain ⟨lo, hi⟩ := arctan_mem_Ioo (y / x)
  exact ⟨sub_pos.mpr hi, by unfold angle; linarith⟩

theorem angle_eq (hw : 0 < w) (ht : t ∈ Set.Ioo 0 π) :
    angle (w * sin t) (w * cos t) = t := by
  have hc : cos t / sin t = tan (π / 2 - t) := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  rw [angle, mul_div_mul_left _ _ hw.ne', hc,
    arctan_tan (by linarith [ht.2]) (by linarith [ht.1]), sub_sub_cancel]

theorem centered_eq (hw : 0 < w) (ht : t ∈ Set.Ioo 0 π) :
    centered (w * sin t) (w * cos t) = w * (t - π / 2) := by
  rw [centered, weight, angle_eq hw ht,
    mul_div_cancel_right₀ _ (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']

theorem sin_angle_pos (x y : ℝ) : 0 < sin (angle x y) :=
  sin_pos_of_pos_of_lt_pi (angle_mem x y).1 (angle_mem x y).2

theorem hasDerivAt_angle (hx : 0 < x) (y : ℝ) :
    HasDerivAt (angle x) (-sin (angle x y) / weight x y) y := by
  apply (((hasDerivAt_id' y).div_const x).arctan.const_sub (π / 2)).congr_deriv
  rw [weight, div_div_eq_mul_div, angle, sin_pi_div_two_sub, ← cos_sq_arctan]
  field_simp

theorem hasDerivAt_weight (hx : 0 < x) (y : ℝ) :
    HasDerivAt (weight x) (cos (angle x y)) y := by
  have hs := sin_angle_pos x y
  apply ((hasDerivAt_const y x).fun_div (hasDerivAt_angle hx y).sin hs.ne').congr_deriv
  rw [weight, div_div_eq_mul_div]
  field_simp
  ring

theorem hasDerivAt_centered (hx : 0 < x) (y : ℝ) :
    HasDerivAt (centered x) (ordinateSlope (angle x y)) y := by
  have hw : 0 < weight x y := div_pos hx (sin_angle_pos x y)
  apply ((hasDerivAt_weight hx y).fun_mul
    ((hasDerivAt_angle hx y).sub_const (π / 2))).congr_deriv
  rw [mul_div_cancel₀ _ hw.ne', ← sub_eq_add_neg, ordinateSlope]

theorem hasDerivAt_ordinateSlope (t : ℝ) :
    HasDerivAt ordinateSlope (-sin t * (t - π / 2)) t := by
  apply (((hasDerivAt_cos t).fun_mul ((hasDerivAt_id' t).sub_const (π / 2))).sub
    (hasDerivAt_sin t)).congr_deriv
  ring

theorem ordinateSlope_mem (ht : t ∈ Set.Icc 0 π) :
    ordinateSlope t ∈ Set.Icc (-(π / 2)) (-1) := by
  have hc : Continuous ordinateSlope := continuous_iff_continuousAt.mpr fun u =>
    (hasDerivAt_ordinateSlope u).continuousAt
  have hp : π / 2 ≤ π := by linarith [pi_pos]
  have hm : ordinateSlope (π / 2) = -1 := by simp [ordinateSlope]
  rcases le_total t (π / 2) with h | h
  · have mono : MonotoneOn ordinateSlope (Set.Icc 0 (π / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) hc.continuousOn
        (fun u _ => (hasDerivAt_ordinateSlope u).hasDerivWithinAt) ?_
      intro u hu
      obtain ⟨lo, hi⟩ := interior_subset hu
      exact mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi lo (hi.trans hp))) (sub_nonpos.mpr hi)
    have h0 : ordinateSlope 0 = -(π / 2) := by simp [ordinateSlope]
    exact ⟨h0.ge.trans (mono ⟨le_rfl, pi_div_two_pos.le⟩ ⟨ht.1, h⟩ ht.1),
      (mono ⟨ht.1, h⟩ ⟨pi_div_two_pos.le, le_rfl⟩ h).trans_eq hm⟩
  · have anti : AntitoneOn ordinateSlope (Set.Icc (π / 2) π) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) hc.continuousOn
        (fun u _ => (hasDerivAt_ordinateSlope u).hasDerivWithinAt) ?_
      intro u hu
      obtain ⟨lo, hi⟩ := interior_subset hu
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (pi_div_two_pos.le.trans lo) hi))
        (sub_nonneg.mpr lo)
    have hπ : ordinateSlope π = -(π / 2) := by simp [ordinateSlope]; ring
    exact ⟨hπ.ge.trans (anti ⟨h, ht.2⟩ ⟨hp, le_rfl⟩ ht.2),
      (anti ⟨le_rfl, hp⟩ ⟨h, ht.2⟩ h).trans_eq hm⟩

theorem centered_sub_le (hx : 0 < x) {u v : ℝ} (h : v ≤ u) :
    |centered x u - centered x v| ≤ π / 2 * (u - v) := by
  rw [← Real.norm_eq_abs]
  refine norm_image_sub_le_of_norm_deriv_le_segment' (b := u)
    (fun y _ => (hasDerivAt_centered hx y).hasDerivWithinAt) ?_ u ⟨h, le_rfl⟩
  intro y _
  have hb := ordinateSlope_mem (Set.Ioo_subset_Icc_self (angle_mem x y))
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hb.1, hb.2.trans (by linarith [pi_pos])⟩

end DelaunayDirect.MinimalFailure.FixedWidth
