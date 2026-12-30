module

public import DelaunayStretch.NumericInterface.RailArcs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace ODERootData

variable (R : ODERootData) {θ x m : ℝ}

def y₀ : ℝ := -(sin R.D) ^ 2 + R.D * R.queryHeight (-R.D)

theorem queryHeight_eq (hθ : θ ∈ Icc (-R.D) R.p) :
    R.queryHeight θ = deriv R.f θ / R.U_star := by
  rw [(R.hasDerivAt_f hθ).deriv]
  rfl

theorem switch_query_balance :
    d R.t * sin (-R.q) - d R.s * sin R.p =
      R.s * R.queryHeight R.p + R.t * R.queryHeight R.q := by
  have hp := (R.hasDerivAt_f (right_mem_Icc.mpr R.neg_D_le_p)).differentiableAt
  have hq := (R.hasDerivAt_f R.q_mem).differentiableAt
  have h : Np R.U_star R.f R.p R.s R.t = 0 := R.Np_zero
  rw [Np_eq R.s_mem R.t_mem hp hq] at h
  rw [R.queryHeight_eq (right_mem_Icc.mpr R.neg_D_le_p), R.queryHeight_eq R.q_mem]
  unfold q
  field_simp [R.U_star_pos.ne']
  linarith only [h]

private theorem reciprocal_price :
    0.62754 < 1 / R.U_star ∧ 1 / R.U_star < 0.62755 := by
  rw [lt_div_iff₀ R.U_star_pos, div_lt_iff₀ R.U_star_pos]
  constructor <;> linarith only [R.U_bracket.1, R.U_bracket.2]

private theorem height_balance (θ : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    R.queryHeightAt θ x * d x ^ 3 + x * d x ^ 2 * sin (-θ) + x * (1 / R.U_star) =
      cos θ := by
  rw [queryHeightAt, Fx, sin_neg, d_sq hx]
  field_simp [(d_pos hx).ne', R.U_star_pos.ne']
  ring

private theorem lt_queryHeightAt (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : m * d x ^ 3 + x * d x ^ 2 * sin (-θ) + x * (1 / R.U_star) < cos θ) :
    m < R.queryHeightAt θ x := by
  apply (mul_lt_mul_iff_of_pos_right (pow_pos (d_pos hx) 3)).mp
  linarith only [h, R.height_balance θ hx]

private theorem queryHeightAt_lt (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : cos θ < m * d x ^ 3 + x * d x ^ 2 * sin (-θ) + x * (1 / R.U_star)) :
    R.queryHeightAt θ x < m := by
  apply (mul_lt_mul_iff_of_pos_right (pow_pos (d_pos hx) 3)).mp
  linarith only [h, R.height_balance θ hx]

theorem D_query_bounds : R.D ∈ Ioo (0.739 : ℝ) 0.7391 := by
  refine ⟨R.D_rail_bounds.1, ?_⟩
  have hu : cos 0.7391 < (0.7391 : ℝ) := by
    refine (cos_lt_sum (n := 5) (by norm_num) (by decide) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ]
  by_contra! h
  have hc := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
    (by linarith [R.D_mem.2, pi_gt_three]) h
  linarith only [hu, hc, h, R.cos_D]

theorem sin_D_query_bounds : sin R.D ∈ Ioo (0.67359 : ℝ) 0.67371 := by
  have hp := sin_pos_of_pos_of_lt_pi R.D_mem.1 (by linarith [R.D_mem.2, pi_gt_three])
  have he := sin_sq_add_cos_sq R.D
  rw [R.cos_D] at he
  obtain ⟨hl, hu⟩ := R.D_query_bounds
  rw [mem_Ioo, ← sq_lt_sq₀ (by norm_num) hp.le, ← sq_lt_sq₀ hp.le (by norm_num)]
  constructor <;> nlinarith only [he, hl, hu]

theorem queryHeight_start_mem : R.queryHeight (-R.D) ∈ Ioo (0.4695 : ℝ) 0.471 := by
  have hw : R.sigma_0 ∈ Ioo (0.876836 : ℝ) 0.876837 := by
    constructor <;> linarith only [abs_le.mp R.box.2.1]
  have hw₀ : R.sigma_0 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hw.1], by linarith only [hw.2]⟩
  have hd : d R.sigma_0 ∈ Ioo (0.48078 : ℝ) 0.48079 := by
    refine ⟨lt_sqrt_of_sq_lt ?_, (sqrt_lt' (by norm_num)).mpr ?_⟩ <;>
      nlinarith only [hw.1, hw.2]
  obtain ⟨wl, wu⟩ := hw
  obtain ⟨dl, du⟩ := hd
  obtain ⟨sl, su⟩ := R.sin_D_query_bounds
  obtain ⟨ul, uu⟩ := R.reciprocal_price
  rw [queryHeight, R.initial]
  constructor
  · apply R.lt_queryHeightAt hw₀
    rw [neg_neg, cos_neg, R.cos_D]
    calc
      _ ≤ 0.4695 * 0.48079 ^ 3 + 0.876837 * 0.48079 ^ 2 * 0.67371 +
          0.876837 * 0.62755 := by gcongr
      _ < _ := lt_trans (by norm_num) R.D_query_bounds.1
  · apply R.queryHeightAt_lt hw₀
    rw [neg_neg, cos_neg, R.cos_D]
    calc
      _ < 0.471 * 0.48078 ^ 3 + 0.876836 * 0.48078 ^ 2 * 0.67359 +
          0.876836 * 0.62754 := R.D_query_bounds.2.trans (by norm_num)
      _ ≤ _ := by gcongr

theorem y₀_mem : R.y₀ ∈ Ioo (-0.107 : ℝ) (-0.105) := by
  obtain ⟨dl, du⟩ := R.D_query_bounds
  obtain ⟨sl, su⟩ := R.sin_D_query_bounds
  obtain ⟨zl, zu⟩ := R.queryHeight_start_mem
  unfold y₀
  constructor
  · exact lt_of_lt_of_le (b := -(0.67371 : ℝ) ^ 2 + 0.739 * 0.4695)
      (by norm_num) (by gcongr)
  · exact lt_of_le_of_lt (b := -(0.67359 : ℝ) ^ 2 + 0.7391 * 0.471)
      (by gcongr) (by norm_num)

theorem root_query_crossing : -1 < R.y₀ ∧ R.y₀ < 2 * R.D ^ 2 - 1 :=
  ⟨by linarith only [R.y₀_mem.1], by nlinarith only [R.y₀_mem.2, R.D_bounds.1]⟩

def rootRightContact : ℝ :=
  R.D * sin R.D - (R.y₀ - -(sin R.D) ^ 2) * tan (-R.D)

def rootLeftContact : ℝ :=
  -(R.D * sin R.D) - (R.y₀ - -(sin R.D) ^ 2) * tan R.D

theorem rootRightContact_eq : R.rootRightContact = sin R.D * (1 + R.y₀) / R.D := by
  have he := sin_sq_add_cos_sq R.D
  rw [R.cos_D] at he
  rw [rootRightContact, tan_neg, tan_eq_sin_div_cos, R.cos_D]
  field_simp [R.D_mem.1.ne']
  linear_combination sin R.D * he

theorem rootLeftContact_eq : R.rootLeftContact = -R.rootRightContact := by
  rw [rootLeftContact, rootRightContact, tan_neg]
  ring

theorem root_contact_span_eq :
    R.rootRightContact - R.rootLeftContact = 2 * sin R.D * (1 + R.y₀) / R.D := by
  rw [R.rootLeftContact_eq, R.rootRightContact_eq]
  ring

theorem root_contact_span : 8 / 5 < R.rootRightContact - R.rootLeftContact := by
  rw [R.root_contact_span_eq, lt_div_iff₀ R.D_mem.1]
  have h := mul_le_mul R.sin_D_query_bounds.1.le (add_le_add_right R.y₀_mem.1.le 1)
    (by norm_num) (by linarith only [R.sin_D_query_bounds.1])
  linarith only [h, R.D_query_bounds.2]

theorem root_control_gap : 0.13 < R.sigma_0 - R.D := by
  linarith only [(abs_le.mp R.box.2.1).1, R.D_rail_bounds.2]

theorem root_radius : railRadius R.sigma (-R.D) R.D (-R.D) < 1 := by
  rw [railRadius, railWidth_start, R.initial]
  exact (div_lt_one (by linarith only [R.root_control_gap, R.D_mem.1])).mpr
    (by linarith only [R.root_control_gap])

theorem restart_phase : R.q ∈ Ioo (-0.4 + 0.0001 : ℝ) (-0.398 - 0.0001) :=
  ⟨by linarith only [R.q_rail_bounds.1], by linarith only [R.q_rail_bounds.2]⟩

theorem switch_controls :
    0 < R.t ∧ R.t < R.s ∧ R.s < 0.9 ∧ R.t / R.s < 1 / 20 :=
  ⟨R.t_mem.1, R.controls.2.1, by linarith only [(abs_le.mp R.box.2.2.2.1).2], R.ratio_mem.2⟩

private theorem control_mem_unit (hx : x ∈ Icc (0.5 : ℝ) 0.89) : x ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

private theorem H_neg_repeat (hθ : θ ∈ Icc R.q R.p) (hx : x ∈ Icc (0.5 : ℝ) 0.89) :
    H R.U_star θ x < 0 := by
  have h₁ : -0.4 < θ := by linarith only [hθ.1, R.q_rail_bounds.1]
  have h₂ := hθ.2.trans_lt R.phase_order.2.2
  have hc : 0.92 ≤ cos θ :=
    le_trans (by nlinarith only [h₁, h₂]) one_sub_sq_div_two_le_cos
  have hs : -0.4 ≤ sin θ := by
    have h := sin_lt (neg_pos.mpr h₂)
    rw [sin_neg] at h
    linarith only [h, h₁]
  have hprod := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have h : 1 + 2 * x ^ 2 < 1.5 * (3 * x * 0.92 + (1 - x ^ 2) * (-0.4)) := by
    nlinarith only [hprod, hx.1, hx.2]
  apply sub_neg.mpr
  refine h.trans_le (mul_le_mul (by linarith only [R.U_bracket.1]) ?_
    (by nlinarith only [hx.1]) R.U_star_pos.le)
  exact add_le_add (mul_le_mul_of_nonneg_left hc (by linarith only [hx.1]))
    (mul_le_mul_of_nonneg_left hs (radicand_pos (control_mem_unit hx)).le)

theorem strictMonoOn_queryHeightAt (hθ : θ ∈ Icc R.q R.p) :
    StrictMonoOn (R.queryHeightAt θ) (Icc (0.5 : ℝ) 0.89) := by
  have hd {x : ℝ} (hx : x ∈ Icc (0.5 : ℝ) 0.89) :
      HasDerivAt (R.queryHeightAt θ) (-(H R.U_star θ x / d x ^ 5) / R.U_star) x :=
    (hasDerivAt_Fx R.U_star θ (control_mem_unit hx)).neg.div_const R.U_star
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hx => (hd hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  rw [(hd hx').deriv]
  exact div_pos (neg_pos.mpr (div_neg_of_neg_of_pos (R.H_neg_repeat hθ hx')
    (pow_pos (d_pos (control_mem_unit hx')) _))) R.U_star_pos

private theorem sin_neg_q_mem : sin (-R.q) ∈ Ioo (0.388 : ℝ) 0.3885 := by
  obtain ⟨hl, hu⟩ := R.q_rail_bounds
  constructor
  · refine lt_of_lt_of_le ?_ (sin_le_sin_of_le_of_le_pi_div_two (x := 0.3989)
      (by linarith [pi_gt_three]) (by linarith [pi_gt_three]) (by linarith))
    exact lt_trans (by norm_num) (sin_gt_sub_cube (by norm_num))
  · refine lt_of_le_of_lt (sin_le_sin_of_le_of_le_pi_div_two (y := 0.399)
      (by linarith [pi_gt_three]) (by linarith [pi_gt_three]) (by linarith)) ?_
    exact (sin_lt_sub_cube_add_pow_five (by norm_num)).trans (by norm_num)

private theorem sin_neg_p_lt : sin (-R.p) < 0.2802 := by
  have hp := abs_le.mp R.box.2.2.1
  refine lt_of_le_of_lt (sin_le_sin_of_le_of_le_pi_div_two (y := 0.284)
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three]) (by linarith)) ?_
  exact (sin_lt_sub_cube_add_pow_five (by norm_num)).trans (by norm_num)

private theorem queryHeightAt_q_lt : R.queryHeightAt R.q 0.63 < 0.814 := by
  have hc : cos R.q < 0.922 := by
    rw [← cos_neg]
    refine lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (x := 0.3989) (by norm_num)
      (by linarith [pi_gt_three, R.q_rail_bounds.1]) (by linarith [R.q_rail_bounds.2])) ?_
    exact (cos_le_one_sub_sq_div_two_add_pow_four _).trans_lt (by norm_num)
  have hd : 0.776 < d 0.63 := lt_sqrt_of_sq_lt (by norm_num)
  have hs := R.sin_neg_q_mem.1
  have hu := R.reciprocal_price.1
  apply R.queryHeightAt_lt (by norm_num)
  calc
    _ < 0.814 * 0.776 ^ 3 + 0.63 * 0.776 ^ 2 * 0.388 + 0.63 * 0.62754 :=
      hc.trans (by norm_num)
    _ ≤ _ := by gcongr

private theorem lt_queryHeightAt_p : 0.883 < R.queryHeightAt R.p 0.5635 := by
  have hc : 0.9596 < cos R.p :=
    lt_of_lt_of_le (by nlinarith only [abs_le.mp R.box.2.2.1]) one_sub_sq_div_two_le_cos
  have hd : d 0.5635 < 0.8262 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hd₀ : 0 < d 0.5635 := d_pos (by norm_num)
  have hp := sin_pos_of_pos_of_lt_pi (neg_pos.mpr R.phase_order.2.2)
    (by linarith [R.neg_D_le_p, R.D_mem.2, pi_gt_three])
  have hs := R.sin_neg_p_lt
  have hu := R.reciprocal_price.2
  apply R.lt_queryHeightAt (by norm_num)
  calc
    _ ≤ 0.883 * 0.8262 ^ 3 + 0.5635 * 0.8262 ^ 2 * 0.2802 + 0.5635 * 0.62755 := by gcongr
    _ < _ := lt_trans (by norm_num) hc

end ODERootData

namespace LowerNumericCertificate

variable {R : ODERootData} (C : LowerNumericCertificate R) {θ z h : ℝ}
include C

theorem query_control_mem (hθ : θ ∈ Icc (-R.D) R.p) :
    R.sigma θ ∈ Ioo (0.5 : ℝ) 0.89 := by
  refine ⟨?_, C.rail_control_lt hθ⟩
  have ha := (C.initial_angle_check θ hθ 0 (by norm_num)).1.1
  rw [show (0.5 : ℝ) = sin (π / 6) by rw [sin_pi_div_six]; norm_num]
  apply (lt_arcsin_iff_sin_lt' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).mp
  linarith only [ha, hθ.2, (abs_le.mp R.box.2.2.1).2, pi_lt_d4]

theorem query_crossing_of_error (hθ : θ ∈ Icc (-R.D) R.p)
    (he : |z - R.queryHeight θ| ≤ 0.05) : |z| < cos θ := by
  have h := abs_sub_le z (R.queryHeight θ) 0
  simp only [sub_zero] at h
  linarith only [h, he, C.query_margin_check θ hθ]

theorem restart_box (he : |z - R.queryHeight R.q| ≤ 0.0001) :
    R.q ∈ Ioo (-2 / 5 : ℝ) (-199 / 500) ∧ z ∈ Ioo (407 / 500 : ℝ) (817 / 1000) := by
  obtain ⟨hl, hu⟩ := C.restart_height_check
  obtain ⟨ql, qu⟩ := R.restart_phase
  exact ⟨⟨by linarith only [ql], by linarith only [qu]⟩,
    ⟨by linarith only [hl, (abs_le.mp he).1], by linarith only [hu, (abs_le.mp he).2]⟩⟩

theorem queryHeight_p_lt : R.queryHeight R.p < 0.883 := by
  have hs : 0.6535 < R.s := by linarith only [(abs_le.mp R.box.2.2.2.1).1]
  have ht : 0.0293 < R.t := by linarith only [(abs_le.mp R.box.2.2.2.2).1]
  have hds : d R.s < 0.757 := (sqrt_lt' (by norm_num)).mpr (by nlinarith only [hs])
  have hdt : d R.t ≤ 1 := by
    rw [d, sqrt_le_iff]
    exact ⟨zero_le_one, by nlinarith [sq_nonneg R.t]⟩
  have hq := R.sin_neg_q_mem
  have hp := R.sin_neg_p_lt
  have hz := C.restart_height_check.1
  have h₁ := mul_le_mul hdt hq.2.le (by linarith only [hq.1]) zero_le_one
  have h₂ := mul_le_mul_of_nonneg_left hp.le (d_pos R.s_mem).le
  have h₃ := mul_le_mul ht.le hz.le (by norm_num) R.t_mem.1.le
  rw [sin_neg] at h₂
  apply (mul_lt_mul_iff_of_pos_left R.s_mem.1).mp
  linarith only [R.switch_query_balance, hs, hds, h₁, h₂, h₃]

theorem switch_entry_control_gap : 0.09 < R.s - R.sigma R.p := by
  have hm := R.strictMonoOn_queryHeightAt (right_mem_Icc.mpr R.q_mem.2)
  have hp := Ioo_subset_Icc_self (C.query_control_mem (right_mem_Icc.mpr R.neg_D_le_p))
  have h := (hm.lt_iff_lt hp (by norm_num : (0.5635 : ℝ) ∈ Icc 0.5 0.89)).mp
    (C.queryHeight_p_lt.trans R.lt_queryHeightAt_p)
  linarith only [h, (abs_le.mp R.box.2.2.2.1).1]

theorem switch_exit_control_gap : 0.60 < R.sigma R.q - R.t := by
  have hm := R.strictMonoOn_queryHeightAt (left_mem_Icc.mpr R.q_mem.2)
  have hq := Ioo_subset_Icc_self (C.query_control_mem R.q_mem)
  have h := (hm.lt_iff_lt (by norm_num : (0.63 : ℝ) ∈ Icc 0.5 0.89) hq).mp
    (R.queryHeightAt_q_lt.trans (lt_trans (by norm_num) C.restart_height_check.1))
  linarith only [h, (abs_le.mp R.box.2.2.2.2).2]

theorem switch_entry_radius (hh : 0 < h) : h / R.s < h / R.sigma R.p :=
  div_lt_div_of_pos_left hh (R.ode R.p (right_mem_Icc.mpr R.neg_D_le_p)).1.1
    (by linarith only [C.switch_entry_control_gap])

theorem switch_exit_radius (hh : 0 < h) : h / R.sigma R.q < h / R.t :=
  div_lt_div_of_pos_left hh R.t_mem.1 (by linarith only [C.switch_exit_control_gap])

theorem switch_flow_radii (l : ℝ) (hh : 0 < h) :
    let γ := railFlow R.sigma l h R.p
    γ.switchRadius R.s < railRadius R.sigma l h R.p ∧
      railRadius R.sigma R.q (γ.nextWidth R.s R.t) R.q < γ.switchRadius R.s := by
  intro γ
  have hγ : 0 < γ.h := railWidth_pos R.sigma l R.p hh
  refine ⟨C.switch_entry_radius hγ, ?_⟩
  have hn : 0 < γ.nextWidth R.s R.t := div_pos (mul_pos hγ R.t_mem.1) R.s_mem.1
  rw [railRadius, railWidth_start]
  apply (C.switch_exit_radius hn).trans_eq
  rw [RailState.nextWidth, RailState.switchRadius, div_right_comm,
    mul_div_cancel_right₀ _ R.t_mem.1.ne']

theorem terminal_parent_controls : R.sigma R.q < 2 / 3 ∧ R.t < 2 / 3 := by
  have ha := (C.repeat_angle_check R.q (left_mem_Icc.mpr R.q_mem.2) 0 (by norm_num)).2.2
  have h : R.sigma R.q < sin 0.71 := by
    apply (arcsin_lt_iff_lt_sin' ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩).mp
    linarith only [ha, R.q_rail_bounds.2]
  exact ⟨h.trans ((sin_lt_sub_cube_add_pow_five (by norm_num)).trans (by norm_num)),
    by linarith only [(abs_le.mp R.box.2.2.2.2).2]⟩

end LowerNumericCertificate
end DelaunayStretch
