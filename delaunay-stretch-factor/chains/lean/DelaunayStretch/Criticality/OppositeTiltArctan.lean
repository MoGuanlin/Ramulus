module

public import DelaunayStretch.Criticality.OppositeTiltSine
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Wedge
open Real Set

variable {w A : ℝ}

def tiltN (w : ℝ) : ℝ := w ^ 2 + w * sin w * cos w - 2 * sin w ^ 2

theorem hasDerivAt_tiltN (w : ℝ) :
    HasDerivAt tiltN (w * (1 + 2 * cos w ^ 2) - 3 * sin w * cos w) w := by
  have h := hasDerivAt_id' w
  have hs := hasDerivAt_sin w
  have hp := (h.fun_mul hs).fun_mul (hasDerivAt_cos w)
  refine (((h.fun_pow 2).fun_add hp).fun_sub ((hs.fun_pow 2).const_mul 2)).congr_deriv ?_
  linear_combination -w * sin_sq_add_cos_sq w

theorem hasDerivAt_deriv_tiltN (w : ℝ) :
    HasDerivAt (deriv tiltN) (4 * sin w * (sin w - w * cos w)) w := by
  rw [show deriv tiltN = _ from funext fun x => (hasDerivAt_tiltN x).deriv]
  have hc := hasDerivAt_cos w
  have hp := (hasDerivAt_id' w).fun_mul (((hc.fun_pow 2).const_mul 2).const_add 1)
  refine (hp.fun_sub (((hasDerivAt_sin w).const_mul 3).fun_mul hc)).congr_deriv ?_
  linear_combination -sin_sq_add_cos_sq w

theorem strictMonoOn_deriv_tiltN : StrictMonoOn (deriv tiltN) (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun w _ => (hasDerivAt_deriv_tiltN w).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro w hw
  rw [(hasDerivAt_deriv_tiltN w).deriv]
  exact mul_pos (mul_pos (by norm_num) (sin_pos_of_mem_Ioo hw)) (sub_pos.mpr (mul_cos_lt_sin hw))

theorem deriv_tiltN_pos (hw : w ∈ Ioo 0 π) : 0 < deriv tiltN w := by
  simpa [(hasDerivAt_tiltN 0).deriv] using
    strictMonoOn_deriv_tiltN (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hw) hw.1

theorem strictMonoOn_tiltN : StrictMonoOn tiltN (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun w _ => (hasDerivAt_tiltN w).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  exact fun _ hw => deriv_tiltN_pos hw

theorem tiltN_pos (hw : w ∈ Ioo 0 π) : 0 < tiltN w := by
  simpa [tiltN] using
    strictMonoOn_tiltN (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hw) hw.1

theorem hasDerivAt_K_div_sq (hw : w ∈ Ioo 0 π) :
    HasDerivAt (fun x => K x / x ^ 2) (tiltN w / (w ^ 3 * sin w ^ 2)) w := by
  have hw₀ := hw.1
  have hs := sin_pos_of_mem_Ioo hw
  refine ((hasDerivAt_K hw).fun_div ((hasDerivAt_id' w).fun_pow 2)
    (pow_ne_zero _ hw₀.ne')).congr_deriv ?_
  calc
    _ = (K w ^ 2 - 2 * K w + w ^ 2 - K w) / w ^ 3 := by field_simp; ring
    _ = _ := by
      rw [K_sq_sub_two_mul_K_add_sq hw, K, cot_eq_cos_div_sin, tiltN]
      field_simp
      ring

theorem strictMonoOn_K_div_sq : StrictMonoOn (fun x => K x / x ^ 2) (Ioo 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hw => (hasDerivAt_K_div_sq hw).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]
  intro w hw
  rw [(hasDerivAt_K_div_sq hw).deriv]
  exact div_pos (tiltN_pos hw) (mul_pos (pow_pos hw.1 _) (sq_pos_of_pos (sin_pos_of_mem_Ioo hw)))

private theorem one_mem_sin_interval : (1 : ℝ) ∈ Ioo 0 π :=
  ⟨zero_lt_one, by linarith only [pi_gt_three]⟩

theorem K_le_sq_mul_K_one (hw : w ∈ Ioc 0 1) : K w ≤ w ^ 2 * K 1 := by
  have hw' : w ∈ Ioo 0 π := ⟨hw.1, hw.2.trans_lt one_mem_sin_interval.2⟩
  have h := strictMonoOn_K_div_sq.monotoneOn hw' one_mem_sin_interval hw.2
  simpa only [one_pow, div_one, div_le_iff₀ (sq_pos_of_pos hw.1), mul_comm (K 1)] using h

theorem convexOn_tan : ConvexOn ℝ (Ico 0 (π / 2)) tan := by
  have hc (x : ℝ) (hx : x ∈ Ico 0 (π / 2)) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le hx.1, hx.2⟩
  have hd : DifferentiableOn ℝ tan (Ico 0 (π / 2)) :=
    fun x hx => (differentiableAt_tan.mpr (hc x hx).ne').differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ico _ _) hd.continuousOn
    (hd.mono interior_subset) ?_
  intro x hx y hy hxy
  have hy' : y ∈ Ico 0 (π / 2) := interior_subset hy
  have hcos := cos_le_cos_of_nonneg_of_le_pi (interior_subset hx).1
    (hy'.2.trans (half_lt_self pi_pos)).le hxy
  rw [deriv_tan, deriv_tan]
  exact one_div_le_one_div_of_le (sq_pos_of_pos (hc y hy'))
    (pow_le_pow_left₀ (hc y hy').le hcos 2)

theorem monotoneOn_tan_div : MonotoneOn (fun x => tan x / x) (Ioo 0 (π / 2)) := by
  intro x hx y hy hxy
  simpa only [tan_zero, sub_zero] using convexOn_tan.secant_mono
    (left_mem_Ico.mpr pi_div_two_pos) (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy)
    hx.1.ne' hy.1.ne' hxy

private theorem half_mem_acute : (1 / 2 : ℝ) ∈ Ioo 0 (π / 2) :=
  ⟨by norm_num, div_lt_div_of_pos_right one_mem_sin_interval.2 zero_lt_two⟩

theorem tan_le_chord (hA : A ∈ Icc 0 (1 / 2)) : tan A ≤ 2 * A * tan (1 / 2) := by
  rcases hA.1.eq_or_lt with h | h
  · simp [← h]
  have hs := monotoneOn_tan_div ⟨h, hA.2.trans_lt half_mem_acute.2⟩ half_mem_acute hA.2
  rw [div_le_div_iff₀ h half_mem_acute.1] at hs
  linarith only [hs]

theorem concaveOn_arctan : ConcaveOn ℝ (Ici 0) arctan := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _) continuous_arctan.continuousOn
    differentiable_arctan.differentiableOn ?_
  rw [interior_Ici, Real.deriv_arctan]
  intro x hx y _ hxy
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (mem_Ioi.mp hx).le hxy 2) 1)

theorem arctan_add_le_tangent {u : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) :
    arctan (w + u) ≤ arctan w + u / (1 + w ^ 2) := by
  rcases hu.eq_or_lt with h | h
  · simp [← h]
  have hs := concaveOn_arctan.slope_le_of_hasDerivAt hw (add_nonneg hw hu)
    (lt_add_of_pos_right w h) (hasDerivAt_arctan w)
  rw [slope_def_field, add_sub_cancel_left, div_le_iff₀ h, one_div_mul_eq_div] at hs
  exact sub_le_iff_le_add'.mp hs

theorem sin_one_le : sin 1 ≤ 101 / 120 := by
  linarith only [sin_le_sub_cube_add_pow_five zero_le_one]

theorem cos_one_gt : 389 / 720 < cos 1 := by
  have h := sum_lt_cos (x := 1) (n := 4) one_ne_zero (by decide) (by decide)
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem K_one_mul_tan_half : K 1 * tan (1 / 2) = (sin 1 - cos 1) / (1 + cos 1) := by
  have ht : tan (1 / 2) * (1 + cos 1) = sin 1 := by
    apply mul_left_cancel₀ (sin_pos_of_mem_Ioo one_mem_sin_interval).ne'
    rw [← mul_assoc, sin_mul_tan_half one_mem_sin_interval]
    linarith only [sin_sq_add_cos_sq 1]
  have hc : 0 < 1 + cos 1 := by linarith only [cos_one_gt]
  rw [eq_div_iff hc.ne', mul_assoc, ht, K_mul_sin one_mem_sin_interval, one_mul]

theorem K_one_mul_tan_half_le : K 1 * tan (1 / 2) ≤ 217 / 1109 := by
  rw [K_one_mul_tan_half, div_le_iff₀ (by linarith only [cos_one_gt])]
  linarith only [sin_one_le, cos_one_gt]

theorem K_mul_tan_div_le (hw : w ∈ Ioc 0 1) (hA : A ∈ Icc 0 (1 / 2)) :
    K w * tan A / (1 + w ^ 2) ≤ A * (K 1 * tan (1 / 2)) := by
  have hk := (K_pos one_mem_sin_interval).le
  have ht := tan_nonneg_of_nonneg_of_le_pi_div_two hA.1 (hA.2.trans half_mem_acute.2.le)
  have ht' := tan_pos_of_pos_of_lt_pi_div_two half_mem_acute.1 half_mem_acute.2
  have hsq : w ^ 2 ≤ 1 := pow_le_one₀ hw.1.le hw.2
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ w ^ 2 * K 1 * (2 * A * tan (1 / 2)) :=
      mul_le_mul (K_le_sq_mul_K_one hw) (tan_le_chord hA) ht (mul_nonneg (sq_nonneg _) hk)
    _ = A * (K 1 * tan (1 / 2)) * (2 * w ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hsq])
      (mul_nonneg hA.1 (mul_nonneg hk ht'.le))

theorem tilt_arctan_le_rational (hw : w ∈ Ioc 0 1) (hA : A ∈ Icc 0 (1 / 2)) :
    arctan (w + K w * tan A) ≤ arctan w + A * (217 / 1109) := by
  have hk := K_pos (show w ∈ Ioo 0 π from ⟨hw.1, hw.2.trans_lt one_mem_sin_interval.2⟩)
  have ht := tan_nonneg_of_nonneg_of_le_pi_div_two hA.1 (hA.2.trans half_mem_acute.2.le)
  refine (arctan_add_le_tangent hw.1.le (mul_nonneg hk.le ht)).trans (add_le_add_right ?_ _)
  exact (K_mul_tan_div_le hw hA).trans (mul_le_mul_of_nonneg_left K_one_mul_tan_half_le hA.1)

theorem tilt_arctan_lt (hw : w ∈ Ioc 0 1) (hA : A ∈ Ioc 0 (w / 2)) :
    arctan (w + K w * tan A) < arctan w + A / 5 := by
  have h : A ≤ 1 / 2 := hA.2.trans (div_le_div_of_nonneg_right hw.2 zero_le_two)
  apply lt_of_le_of_lt (tilt_arctan_le_rational hw ⟨hA.1.le, h⟩)
  linarith only [hA.1]

theorem tilt_arctan_le (hw : w ∈ Ioc 0 1) (hA : A ∈ Icc 0 (w / 2)) :
    arctan (w + K w * tan A) ≤ arctan w + A / 5 := by
  rcases hA.1.eq_or_lt with h | h
  · simp [← h]
  · exact (tilt_arctan_lt hw ⟨h, hA.2⟩).le

end DelaunayStretch.Wedge
