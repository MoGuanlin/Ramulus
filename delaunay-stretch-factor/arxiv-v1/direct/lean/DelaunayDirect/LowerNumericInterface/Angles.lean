module

public import DelaunayDirect.NumericInterface.ODERootData
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.ODERootData

open Real Set

variable (R : ODERootData)

private theorem lower_control_box :
    R.t_star ∈ Ioo 0.02 0.0294 ∧ R.s ∈ Ioo 0.65 0.654 := by
  have hb := R.box
  simp only [ODE.InRootBox, abs_le] at hb
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem lower_controls :
    0 < R.t_star ∧ R.t_star < 0.55 ∧ 0.65 < R.s ∧ R.s < 1 ∧
      R.t_star / R.s ∈ Ioo 0 0.046 := by
  obtain ⟨⟨_, ht⟩, hs, _⟩ := R.lower_control_box
  obtain ⟨ht₀, hts, hs₁⟩ := R.control_order
  have hs₀ := ht₀.trans hts
  exact ⟨ht₀, by linarith, hs, hs₁, div_pos ht₀ hs₀, (div_lt_iff₀ hs₀).mpr (by linarith)⟩

theorem lower_angle_scales : 1.57 < π / 2 ∧ 2 * R.D < 1.50 :=
  ⟨by linarith [pi_gt_d2], by linarith [R.D_bracket.2]⟩

theorem lower_entry_angles :
    π / 2 - R.D < arcsin R.sigma_0 ∧ arcsin R.t_star < 0.68 ∧ 0.68 < π / 2 := by
  have hπ := R.lower_angle_scales.1
  refine ⟨?_, ?_, by linarith⟩
  · have h := abs_le.mp R.box.2.1
    rw [lt_arcsin_iff_sin_lt' ⟨by linarith [R.D_mem.2], sub_lt_self _ R.D_mem.1⟩,
      sin_pi_div_two_sub, R.cos_D]
    linarith [R.D_bracket.2]
  · rw [arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩]
    exact lt_trans (by linarith [R.lower_controls.2.1])
      (sin_gt_sub_cube (x := 0.68) (by norm_num))

private theorem lower_phase_box :
    R.p ∈ Ioo (-0.29) (-0.28) ∧ R.q ∈ Ioo (-0.40) (-0.39) := by
  have hb := R.box
  simp only [ODE.InRootBox, abs_le] at hb
  unfold q ODE.q
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem arccos_lo_lt : arccos 0.55 < 1 := by
  rw [← strictAntiOn_cos.lt_iff_gt ⟨zero_le_one, by linarith [two_le_pi]⟩
    ⟨arccos_nonneg _, arccos_le_pi _⟩, cos_arccos (by norm_num) (by norm_num)]
  exact lt_of_le_of_lt (cos_le_one_sub_sq_div_two_add_pow_four _) (by norm_num)

private theorem lt_arccos_hi : 0.46 < arccos 0.89 := by
  rw [← strictAntiOn_cos.lt_iff_gt ⟨arccos_nonneg _, arccos_le_pi _⟩
    ⟨by norm_num, by linarith [two_le_pi]⟩, cos_arccos (by norm_num) (by norm_num)]
  exact lt_of_lt_of_le (by norm_num) one_sub_sq_div_two_le_cos

private theorem lt_arccos_of_le {x : ℝ} (hx : x ≤ 0.654) : 0.85 < arccos x := by
  have h : arcsin x < 0.72 := by
    rw [arcsin_lt_iff_lt_sin' ⟨by linarith [pi_gt_d2], by linarith [pi_gt_d2]⟩]
    exact hx.trans_lt ((by norm_num : (0.654 : ℝ) < 0.72 - 0.72 ^ 3 / 6).trans
      (sin_gt_sub_cube (by norm_num)))
  rw [arccos_eq_pi_div_two_sub_arcsin]
  linarith [pi_gt_d2]

theorem lower_first_upper :
    -1.75 < -R.D - arccos 0.55 ∧ R.p - arccos 0.89 < -0.74 :=
  ⟨by linarith [R.D_bracket.2, arccos_lo_lt], by linarith [R.lower_phase_box.1.2, lt_arccos_hi]⟩

theorem lower_first_lower :
    -0.28 < -R.D + arccos 0.89 ∧ R.p + arccos 0.55 < 0.72 :=
  ⟨by linarith [R.D_bracket.2, lt_arccos_hi], by linarith [R.lower_phase_box.1.2, arccos_lo_lt]⟩

theorem lower_later_positive :
    0.45 < R.q + arccos 0.65 ∧ R.p + arccos 0.55 < 1.96 :=
  ⟨by linarith [R.lower_phase_box.2.1, lt_arccos_of_le (x := 0.65) (by norm_num)],
    by linarith [R.lower_first_lower.2]⟩

theorem lower_later_magnitude :
    0.45 < -R.p + arccos 0.65 ∧ -R.q + arccos 0.55 < 1.96 :=
  ⟨by linarith [R.phase_order.2.2.2, R.phase_order.2.1, R.lower_later_positive.1],
    by linarith [R.lower_phase_box.2.1, arccos_lo_lt]⟩

theorem lower_contact_fan :
    0.45 < R.p + arccos R.s ∧ R.p + R.s + R.t_star + arccos R.t_star < 1.96 := by
  have ht : 0.02 < arcsin R.t_star := by
    rw [lt_arcsin_iff_sin_lt' ⟨by linarith [pi_gt_d2], by linarith [pi_gt_d2]⟩]
    exact (sin_lt (by norm_num)).trans R.lower_control_box.1.1
  constructor
  · linarith [R.lower_phase_box.1.1, lt_arccos_of_le R.lower_control_box.2.2.le]
  · have hq := R.lower_phase_box.2.1
    unfold q ODE.q at hq
    rw [arccos_eq_pi_div_two_sub_arcsin]
    linarith [pi_lt_d2]

theorem lower_closing_fan :
    0.45 < R.q + π / 2 - 0.68 ∧ R.q + π / 2 + 0.68 < 1.96 :=
  ⟨by linarith [R.lower_phase_box.2.1, pi_gt_d2], by linarith [R.lower_phase_box.2.2, pi_lt_d2]⟩

end DelaunayDirect.ODERootData
