module

public import DelaunayStretch.NumericInterface.RailArcs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set

namespace Calibration

theorem tail_lengths_le {h u v : ℝ} (hmean : (u + v) / 2 ≤ 2.5 * h)
    (hdiff : |u - v| ≤ 2 * h) : u ≤ 3.5 * h ∧ v ≤ 3.5 * h := by
  obtain ⟨hl, hu⟩ := abs_le.mp hdiff
  constructor <;> linarith

theorem right_top_x : (1 + 0.177 + 0.064 : ℝ) ∈ Ioo 0 1.25 := by
  norm_num

theorem right_bottom_x :
    0.831 + 0.593 * (1 - cos 0.997) + 0.064 ∈ Ioo (0 : ℝ) 1.25 := by
  constructor
  · linarith only [cos_le_one 0.997]
  · linarith only [one_sub_sq_div_two_le_cos (x := 0.997)]

end Calibration

open Calibration

theorem ODERootData.switch_x_le (R : ODERootData) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 0.593)
    (A : ℝ) : r * (cos A - cos R.switchArc.start) ≤ 0.593 * (1 - cos 0.997) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ R.switchArc.start by linarith only [R.switch_angles.1.1])
    (by linarith [pi_gt_three]) R.switch_angles.1.2.le
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (cos_le_one A) hc) hr.1).trans
    (mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.mpr (cos_le_one _)))

namespace LowerNumericCertificate

variable {R : ODERootData} (C : LowerNumericCertificate R)
include C

theorem first_tail_lengths {u v : ℝ} (hmean : (u + v) / 2 ≤ 2.5 * R.cycleWidth 1)
    (hdiff : |u - v| ≤ 2 * R.cycleWidth 1) : u < 0.064 ∧ v < 0.064 := by
  have ht : 3.5 * R.cycleWidth 1 < 0.064 := by linarith only [C.cycleWidth_one_mem.2]
  obtain ⟨hu, hv⟩ := tail_lengths_le hmean hdiff
  exact ⟨hu.trans_lt ht, hv.trans_lt ht⟩

theorem right_x_bounds {f : RailState} {n : ℕ}
    (E : BlockError f (railFlow R.sigma (-R.D) R.D R.p) n (R.cycleWidth n)) (A : ℝ) :
    1 + f.shortLength R.D + 0.064 < 1.25 ∧
    f.longX R.D (-R.D) R.p + f.switchRadius R.s * (cos A - cos R.switchArc.start) +
      0.064 < 1.25 := by
  obtain ⟨hs, _, hx⟩ := C.initial_block E
  obtain ⟨hr, _⟩ := C.initial_switch E.width
  have hA := R.switch_x_le ⟨by linarith only [hr.1], hr.2.le⟩ A
  exact ⟨by linarith only [hs.2, right_top_x.2], by linarith only [hx.2, hA, right_bottom_x.2]⟩

end LowerNumericCertificate

theorem ODERootData.upper_support_angle (R : ODERootData) :
    0.60 ∈ Ioo R.rootEnd (π / 2) :=
  ⟨R.rootEnd_mem.2.trans (by norm_num), by linarith only [pi_gt_three]⟩

theorem ODERootData.upper_support_after_root (R : ODERootData) :
    cos (0.60 - R.rootEnd) < 0.88 := by
  calc
    _ ≤ cos 0.507 := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (by linarith only [R.rootEnd_mem.1, pi_gt_three]) (by linarith only [R.rootEnd_mem.2])
    _ < _ := (cos_le_one_sub_sq_div_two_add_pow_four _).trans_lt (by norm_num)

theorem ODERootData.upper_support_with_tail (R : ODERootData) :
    cos (0.60 - R.rootEnd) + 0.064 < 1 := by
  linarith only [R.upper_support_after_root]

namespace Calibration

theorem upper_support_vs_lower : 1.25 * cos 0.60 - 0.105 * sin 0.60 < 1 := by
  linarith only [cos_le_one_sub_sq_div_two_add_pow_four 0.60,
    sin_gt_sub_cube (show (0 : ℝ) < 0.60 by norm_num)]

theorem lower_support_vs_upper_or_tail :
    1.25 * cos 1.08 + 0.171 * sin 1.08 < sin 1.08 := by
  linarith only [cos_le_one_sub_sq_div_two_add_pow_four 1.08,
    sin_gt_sub_cube (show (0 : ℝ) < 1.08 by norm_num)]

variable {x y A B : ℝ}

theorem normal_value_le {X Y : ℝ} (hB : B ∈ Icc 0 (π / 2)) (hx : x ≤ X) (hy : y ≤ Y) :
    x * cos B + y * sin B ≤ X * cos B + Y * sin B := by
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hB.1, pi_pos]) hB.2
  have hs := sin_nonneg_of_nonneg_of_le_pi hB.1 (by linarith [hB.2, pi_pos])
  exact add_le_add (mul_le_mul_of_nonneg_right hx hc) (mul_le_mul_of_nonneg_right hy hs)

theorem upper_support_lt_one (hx : x ≤ 1.25) (hy : y ≤ -0.105) :
    x * cos 0.60 + y * sin 0.60 < 1 := by
  refine (normal_value_le ⟨by norm_num, by linarith [pi_gt_three]⟩ hx hy).trans_lt ?_
  rw [neg_mul, ← sub_eq_add_neg]
  exact upper_support_vs_lower

theorem lower_support_lt_start (hx : x ≤ 1.25) (hy : -0.171 ≤ y) :
    x * cos 1.08 - y * sin 1.08 < sin 1.08 := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact (normal_value_le ⟨by norm_num, by linarith [pi_gt_three]⟩ hx
    (neg_le.mp hy)).trans_lt lower_support_vs_upper_or_tail

theorem central_top_width : π / 2 - 0.60 < π / 3 := by
  linarith only [pi_lt_d2]

theorem central_bottom_angles : π / 3 < 1.06 ∧ 1.82 < 2 * π / 3 := by
  exact ⟨by linarith only [pi_lt_d2], by linarith only [pi_gt_three]⟩

theorem ordinary_projection_angle : 0.508 < π / 6 := by
  linarith only [pi_gt_d2]

theorem railK_lt_projection (h : |A - B| < π / 6) : railK < cos (A - B) := by
  rw [← cos_pi_div_six_eq_railK, ← cos_abs (A - B)]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h

theorem central_top_projection (ha : A ∈ Icc 0.60 (π / 2)) :
    railK < cos (A - (0.60 + π / 2) / 2) := by
  apply railK_lt_projection
  apply abs_lt.mpr
  constructor <;> linarith only [ha.1, ha.2, central_top_width]

theorem central_bottom_projection (ha : A ∈ Icc (1.06 : ℝ) 1.82) :
    railK < sin A := by
  rw [← cos_sub_pi_div_two]
  apply railK_lt_projection
  apply abs_lt.mpr
  constructor <;> linarith only [ha.1, ha.2, central_bottom_angles.1, central_bottom_angles.2]

theorem ordinary_projection (ha : A ∈ Icc (0.092 : ℝ) 1.10) :
    railK < cos (A - 0.60) := by
  have h : |A - 0.60| ≤ 0.508 := abs_le.mpr ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  exact railK_lt_projection (h.trans_lt ordinary_projection_angle)

end Calibration

theorem LowerNumericCertificate.long_projections_at_level {R : ODERootData}
    (C : LowerNumericCertificate R) {a θ x z : ℝ} (ha : a ∈ Icc (-R.D) R.p)
    (hx : |arcsin x - arcsin (R.sigma a)| ≤ 0.001) (hlevel : railLongAngle a x = 1.08)
    (hθ : θ ∈ Icc (-R.D) R.p) (hz : |arcsin z - arcsin (R.sigma θ)| ≤ 0.001) :
    (θ ≤ a → railK < sin (railLongAngle θ z)) ∧
    (a ≤ θ → railK < cos (railLongAngle θ z - 0.60)) := by
  obtain ⟨h₁, h₂⟩ := C.long_angles_at_level ha hx hlevel hθ hz
  obtain ⟨hl, hu⟩ := (C.initial_angles hθ hz).2
  exact ⟨fun h => central_bottom_projection ⟨(h₁ h).le, hu.le⟩,
    fun h => ordinary_projection ⟨by linarith only [hl], (h₂ h).le⟩⟩

namespace Calibration

variable {x y A : ℝ}

theorem short_projections (ha : A ∈ Icc (0.27 : ℝ) 0.34) :
    cos 0.33 ≤ cos (A - 0.60) ∧ railK < cos (A - 0.68) := by
  have h : |A - 0.60| ≤ 0.33 := abs_le.mpr ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have h' : |A - 0.68| ≤ 0.41 := abs_le.mpr ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  rw [← cos_abs (A - 0.60)]
  exact ⟨cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three]) h,
    railK_lt_projection (h'.trans_lt (by linarith only [ordinary_projection_angle]))⟩

theorem single_circle_ratio : 0.90 < sin 0.754 / 0.754 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.754)]
  exact lt_trans (by norm_num) (sin_gt_sub_cube (by norm_num))

theorem single_circle_sinc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1.508) :
    sin 0.754 / 0.754 ≤ sinc (θ / 2) := by
  rw [← sinc_of_ne_zero (by norm_num : (0.754 : ℝ) ≠ 0)]
  have hu : (0.754 : ℝ) ≤ π / 2 := by linarith only [pi_gt_three]
  have hl : θ / 2 ≤ 0.754 := by linarith only [hθ.2]
  exact strictAntiOn_sinc.antitoneOn ⟨div_nonneg hθ.1 zero_le_two, hl.trans hu⟩
    ⟨by norm_num, hu⟩ hl

theorem RailArc.subarc_ratio {arc : RailArc} (hw : arc.span ≤ 1.508)
    (hx : x ≤ arc.start) (hy : arc.finish ≤ y) (hyx : y < x) :
    sin 0.754 / 0.754 ≤ 2 * sin ((x - y) / 2) / (x - y) := by
  have h := single_circle_sinc ⟨(sub_pos.mpr hyx).le, (sub_le_sub hx hy).trans hw⟩
  rw [sinc_of_ne_zero (half_pos (sub_pos.mpr hyx)).ne', div_div_eq_mul_div, mul_comm _ 2] at h
  exact h

theorem RailArc.subarc_chord {arc : RailArc} {r : ℝ} (hw : arc.span ≤ 1.508)
    (hx : x ≤ arc.start) (hy : arc.finish ≤ y) (hyx : y ≤ x) (hr : 0 ≤ r) :
    railK * (r * (x - y)) ≤ 2 * r * sin ((x - y) / 2) := by
  rcases hyx.eq_or_lt with rfl | h
  · simp
  have hk : railK < 0.90 := railK_mem.2.trans (by norm_num)
  have hratio := (hk.trans single_circle_ratio).trans_le (RailArc.subarc_ratio hw hx hy h)
  have hchord := (lt_div_iff₀ (sub_pos.mpr h)).mp hratio
  simpa only [mul_assoc, mul_left_comm r] using mul_le_mul_of_nonneg_left hchord.le hr

end Calibration
end DelaunayStretch
