module

public import DelaunayStretch.Criticality.OppositeTiltNonnegativeDirection
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set

namespace Wedge

variable {w A v δ : ℝ}

theorem sin_lt_of_le_tiltV₀ (hw : w ∈ Ioo 0 (π / 2)) (hv : 0 ≤ v) (hle : v ≤ tiltV₀ w) :
    sin v < 4 / 5 * w * sin w := by
  obtain ⟨hu, hs⟩ := tilt_sine_bounds hw
  exact (sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans hv) hu.le hle).trans_lt hs

theorem shift_le_tiltV₀_of_nonpos (hw : w ∈ Ioo 0 π) (hA : A ∈ Ioc (-(π / 2)) 0)
    (hb : v ≤ 2 * arctan (w + K w * tan A) - tiltLambda) : v ≤ tiltV₀ w := by
  have ht := tan_nonpos_of_nonpos_of_neg_pi_div_two_le hA.2 hA.1.le
  have h : w + K w * tan A ≤ w :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (K_pos hw).le ht)
  exact hb.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (arctan_mono h) zero_le_two) _)

theorem shifted_product_lt_of_nonpos_angle (hw : w ∈ Ioo 0 (π / 2))
    (hA : A ∈ Ioc (-(π / 2)) 0) (hv : 0 ≤ v)
    (hb : v ≤ 2 * arctan (w + K w * tan A) - tiltLambda) (z : ℝ) :
    sin v * sin z < 4 / 5 * w * sin w := by
  have hle := shift_le_tiltV₀_of_nonpos ⟨hw.1, hw.2.trans (half_lt_self pi_pos)⟩ hA hb
  have hvπ := hle.trans ((tiltV₀_lt_pi_div_two hw.2.le).trans (half_lt_self pi_pos)).le
  exact (mul_le_of_le_one_right (sin_nonneg_of_nonneg_of_le_pi hv hvπ) (sin_le_one z)).trans_lt
    (sin_lt_of_le_tiltV₀ hw hv hle)

theorem scaled_shift_lt_tiltV₀ (hw : w ∈ Ioc 0 1) (hA : 0 ≤ A) (hAv : 2 * A < v)
    (hvw : v ≤ w) (hb : v ≤ 2 * arctan (w + K w * tan A) - tiltLambda) :
    4 / 5 * v < tiltV₀ w := by
  have ha : A ≤ w / 2 := by linarith only [hAv, hvw]
  rw [tiltV₀]
  linarith only [hb, tilt_arctan_le hw ⟨hA, ha⟩, hAv]

theorem four_fifths_mul_sin_le (hv : v ∈ Icc 0 π) :
    4 / 5 * sin v ≤ sin (4 / 5 * v) := by
  simpa only [smul_eq_mul, sin_zero, mul_zero, zero_add] using
    strictConcaveOn_sin_Icc.concaveOn.2 (left_mem_Icc.mpr pi_pos.le) hv
      (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)

theorem sin_lt_of_scaled_shift_le_tiltV₀ (hw : w ∈ Ioo 0 (π / 2)) (hv : v ∈ Icc 0 π)
    (hle : 4 / 5 * v ≤ tiltV₀ w) : sin v < w * sin w := by
  have hs := sin_lt_of_le_tiltV₀ hw (mul_nonneg (by norm_num) hv.1) hle
  rw [mul_assoc] at hs
  exact (mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4 / 5)).mp
    ((four_fifths_mul_sin_le hv).trans_lt hs)

theorem shifted_product_lt_of_le_opening {z : ℝ} (hw : w ∈ Ioo 0 (π / 2))
    (hv : v ∈ Icc 0 w) (hz : z ∈ Icc 0 w) : sin v * sin z < w * sin w := by
  have hπ := hw.2.trans (half_lt_self pi_pos)
  have hs := sin_pos_of_pos_of_lt_pi hw.1 hπ
  have hl := neg_nonpos.mpr pi_div_two_pos.le
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (sin_lt hw.1) hs)
  exact mul_le_mul (sin_le_sin_of_le_of_le_pi_div_two (hl.trans hv.1) hw.2.le hv.2)
    (sin_le_sin_of_le_of_le_pi_div_two (hl.trans hz.1) hw.2.le hz.2)
    (sin_nonneg_of_nonneg_of_le_pi hz.1 (hz.2.trans hπ.le)) hs.le

theorem shifted_product_lt_of_pos_angle (hw : w ∈ Ioo 0 (π / 2)) (hA : 0 < A)
    (hv : δ + A ∈ Ioc 0 w) (hz : 0 < w + δ - A)
    (hb : δ + A ≤ 2 * arctan (w + K w * tan A) - tiltLambda) :
    sin (δ + A) * sin (w + δ - A) < w * sin w := by
  have hπ := hw.2.trans (half_lt_self pi_pos)
  have hvπ : δ + A ∈ Icc 0 π := ⟨hv.1.le, hv.2.trans hπ.le⟩
  have hp := mul_le_of_le_one_right (sin_nonneg_of_mem_Icc hvπ) (sin_le_one (w + δ - A))
  rcases lt_or_ge 1 w with h | h
  · have hs := sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans hv.1.le) hw.2.le hv.2
    exact (hp.trans hs).trans_lt (lt_mul_of_one_lt_left (sin_pos_of_pos_of_lt_pi hw.1 hπ) h)
  rcases le_or_gt (δ + A) (2 * A) with ha | ha
  · exact shifted_product_lt_of_le_opening hw (Ioc_subset_Icc_self hv)
      ⟨hz.le, by linarith only [ha]⟩
  · have hle := scaled_shift_lt_tiltV₀ ⟨hw.1, h⟩ hA.le ha hv.2 hb
    exact hp.trans_lt (sin_lt_of_scaled_shift_le_tiltV₀ hw hvπ hle.le)

end Wedge

namespace DiskChain

variable {n : ℕ} {C : DiskChain n} {j : Fin n}

namespace IsWedge

variable (hw : C.IsWedge j.castSucc)
include hw

theorem k_nonneg_of_oppositeA_mem (hA : C.oppositeA j ∈ Icc 0 (C.meanRailAngle j.castSucc)) :
    0 ≤ Wedge.k (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) (C.meanRailAngle j.castSucc) := by
  rw [← mul_nonneg_iff_of_pos_right (sin_pos_of_mem_Ioo hw.angle_mem), hw.k_mul_sin_eq]
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hA.1 (hA.2.trans hw.angle_mem.2.le))
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hA.2)
      ((sub_le_self _ hA.1).trans hw.angle_mem.2.le))

variable {δ : ℝ}

theorem tiltBound_of_shifted_product_lt
    (hk : 0 ≤ Wedge.k (C.g j.castSucc.castSucc) (C.g j.castSucc.succ) (C.meanRailAngle j.castSucc))
    (hlt : let w := C.meanRailAngle j.castSucc
           let A := C.oppositeA j
           sin (δ + A) * sin (w + δ - A) < w * sin w) :
    C.TiltBound j δ := by
  apply (hw.tiltBound_iff_shifted_product δ).mpr
  refine hlt.trans_le ?_
  rw [mul_comm (sin _)]
  exact mul_le_mul_of_nonneg_right (hw.curvature_estimate.2 hk) (sin_pos_of_mem_Ioo hw.angle_mem).le

theorem tiltBound_of_shift_pos (hδ : 0 < δ) (hu : C.meanRailAngle j.castSucc < π / 2)
    (hv : δ + C.oppositeA j ∈ Ioc 0 (C.meanRailAngle j.castSucc))
    (hb : δ + C.oppositeA j ≤ 2 * C.oppositeT j - Wedge.tiltLambda) :
    C.TiltBound j δ := by
  have hopen : C.meanRailAngle j.castSucc ∈ Ioo 0 (π / 2) := ⟨hw.angle_mem.1, hu⟩
  rw [C.oppositeT_eq_arctan] at hb
  rcases le_or_gt (C.oppositeA j) 0 with ha | ha
  · apply hw.tiltBound_of_shifted_product_le
    exact (Wedge.shifted_product_lt_of_nonpos_angle hopen
      ⟨(C.oppositeA_mem j).1, ha⟩ hv.1.le hb _).le
  · have hAw := (le_add_of_nonneg_left hδ.le).trans hv.2
    have hz := sub_pos.mpr (hAw.trans_lt (lt_add_of_pos_right _ hδ))
    exact hw.tiltBound_of_shifted_product_lt (hw.k_nonneg_of_oppositeA_mem ⟨ha.le, hAw⟩)
      (Wedge.shifted_product_lt_of_pos_angle hopen ha hv hz hb)

end IsWedge
end DiskChain
end DelaunayStretch
