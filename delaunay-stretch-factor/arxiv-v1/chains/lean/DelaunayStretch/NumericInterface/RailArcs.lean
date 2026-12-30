module

public import DelaunayStretch.NumericInterface.RailBlocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set

namespace Calibration

def railK : ℝ := √3 / 2

theorem cos_pi_div_six_eq_railK : cos (π / 6) = railK := cos_pi_div_six

theorem railK_mem : railK ∈ Ioo (0.866 : ℝ) 0.867 := by
  unfold railK
  exact ⟨(lt_div_iff₀ zero_lt_two).mpr (lt_sqrt_of_sq_lt (by norm_num)),
    (div_lt_iff₀ zero_lt_two).mpr ((sqrt_lt' (by norm_num)).mpr (by norm_num))⟩

structure RailArc where
  start : ℝ
  finish : ℝ

def RailArc.span (A : RailArc) : ℝ := A.start - A.finish

def RailArc.xAdvance (A : RailArc) : ℝ := cos A.finish - cos A.start

theorem RailArc.xAdvance_pos {A : RailArc} (hx : A.start ≤ π) (hy : |A.finish| < A.start) :
    0 < A.xAdvance := by
  rw [RailArc.xAdvance, sub_pos, ← cos_abs A.finish]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hx hy

private theorem arc_bounds {A : RailArc} (hx : A.start ≤ π) (hy : -A.start < A.finish)
    (hxy : A.finish < A.start) (hw : A.start - A.finish < 1.508) :
    A.span ∈ Ioo (0 : ℝ) 1.508 ∧ 0 < A.xAdvance :=
  ⟨⟨sub_pos.mpr hxy, hw⟩, RailArc.xAdvance_pos hx (abs_lt.mpr ⟨hy, hxy⟩)⟩

variable {a : ℝ}

theorem arcsin_terminal_mem (ha : a ∈ terminalControls) :
    arcsin a ∈ Ioo (0.7932 : ℝ) 0.7934 := by
  constructor
  · apply (lt_arcsin_iff_sin_lt' ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩).mpr
    exact (sin_lt_sub_cube_add_pow_five (by norm_num)).trans_le
      (le_trans (by norm_num) ha.1)
  · apply (arcsin_lt_iff_lt_sin' ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩).mpr
    refine ha.2.trans_lt (lt_trans ?_ (sum_lt_sin_of_pos (n := 4)
      (by norm_num) (by decide) (by decide)))
    norm_num [Finset.sum_range_succ]

end Calibration

open Calibration

namespace ODERootData

variable (R : ODERootData) {a : ℝ}

def rootEnd : ℝ := π / 2 - 2 * R.D

theorem arcsin_D : arcsin R.D = π / 2 - R.D := by
  apply arcsin_eq_of_sin_eq (by rw [sin_pi_div_two_sub, R.cos_D])
  exact ⟨by linarith [R.D_mem.2, pi_gt_three], sub_le_self _ R.D_mem.1.le⟩

theorem D_rail_bounds : R.D ∈ Ioo (0.739 : ℝ) 0.7393 := by
  have hl : (0.739 : ℝ) < cos 0.739 := by
    refine lt_trans ?_ (sum_lt_cos (n := 4) (by norm_num) (by decide) (by decide))
    norm_num [Finset.sum_range_succ]
  have hu : cos 0.7393 < (0.7393 : ℝ) :=
    (cos_le_one_sub_sq_div_two_add_pow_four _).trans_lt (by norm_num)
  constructor
  · by_contra! h
    have hc := cos_le_cos_of_nonneg_of_le_pi R.D_mem.1.le (by linarith [pi_gt_three]) h
    linarith only [hl, hc, h, R.cos_D]
  · by_contra! h
    have hc := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (by linarith [R.D_mem.2, pi_gt_three]) h
    linarith only [hu, hc, h, R.cos_D]

theorem rootEnd_mem : R.rootEnd ∈ Ioo (0.092 : ℝ) 0.093 := by
  unfold rootEnd
  exact ⟨by linarith [R.D_rail_bounds.2, pi_gt_d4], by linarith [R.D_rail_bounds.1, pi_lt_d4]⟩

def switchArc : RailArc := ⟨-R.p + arcsin R.s, R.q + arcsin R.t⟩

theorem switch_endpoints :
    R.switchArc.start = railLongAngle R.p R.s ∧
    R.switchArc.finish = railLongAngle (-R.q) R.t := by
  simp only [switchArc, railLongAngle, sub_eq_add_neg, neg_neg, add_comm, and_self]

theorem switch_short_eq : railShortAngle R.p R.s = railShortAngle (-R.q) R.t := by
  unfold railShortAngle q Calibration.q
  linarith only [R.arcsin_sub]

theorem switch_span : R.switchArc.span = 2 * (R.s + R.t) := by
  simp only [RailArc.span, switchArc, q, Calibration.q]
  linarith only [R.arcsin_sub]

theorem q_rail_bounds : R.q ∈ Ioo (-0.399 : ℝ) (-0.3989) := by
  obtain ⟨_, _, hp, hs, ht⟩ := R.box
  unfold q Calibration.q
  constructor <;> linarith only [abs_le.mp hp, abs_le.mp hs, abs_le.mp ht]

theorem arcsin_t_mem : arcsin R.t ∈ Ioo (0.0293 : ℝ) 0.0294 := by
  have ht := abs_le.mp R.box.2.2.2.2
  constructor
  · apply (lt_arcsin_iff_sin_lt' ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩).mpr
    exact (sin_lt (by norm_num)).trans (by linarith only [ht.1])
  · apply (arcsin_lt_iff_lt_sin' ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩).mpr
    exact lt_trans (by linarith only [ht.2]) (sin_gt_sub_cube (by norm_num))

theorem switch_angles :
    R.switchArc.start ∈ Ioo (0.996 : ℝ) 0.997 ∧
    R.switchArc.finish ∈ Ioo (-0.370 : ℝ) (-0.369) := by
  obtain ⟨_, _, hp, hs, ht⟩ := R.box
  obtain ⟨hl, hu⟩ := R.arcsin_t_mem
  simp only [switchArc, mem_Ioo]
  constructor
  · constructor <;> linarith only [R.arcsin_sub, hl, hu, abs_le.mp hp, abs_le.mp hs, abs_le.mp ht]
  · constructor <;> linarith only [hl, hu, R.q_rail_bounds.1, R.q_rail_bounds.2]

theorem switch_arc_bounds :
    R.switchArc.span ∈ Ioo (0 : ℝ) 1.508 ∧ 0 < R.switchArc.xAdvance := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := R.switch_angles
  apply arc_bounds <;> linarith [pi_gt_three]

def terminalShortArc (a : ℝ) : RailArc := ⟨R.q + arcsin a, R.q + a⟩

def terminalLongArc (a : ℝ) : RailArc := ⟨-R.q + arcsin a, -R.q - a⟩

theorem terminal_endpoints (a : ℝ) :
    (R.terminalShortArc a).start = railShortAngle R.q a ∧
    (R.terminalLongArc a).start = railLongAngle R.q a ∧
    (R.terminalLongArc a).finish = -(R.terminalShortArc a).finish := by
  simp only [terminalShortArc, terminalLongArc, railShortAngle, railLongAngle]
  exact ⟨add_comm _ _, by ring, by ring⟩

theorem terminal_short_span (a : ℝ) : (R.terminalShortArc a).span = arcsin a - a := by
  simp [RailArc.span, terminalShortArc]

theorem terminal_long_span (a : ℝ) : (R.terminalLongArc a).span = arcsin a + a := by
  simp only [RailArc.span, terminalLongArc]
  ring

theorem terminal_short_angles (ha : a ∈ terminalControls) :
    (R.terminalShortArc a).start ∈ Ioo (0.394 : ℝ) 0.395 ∧
    (R.terminalShortArc a).finish ∈ Ioo (0.313 : ℝ) 0.314 := by
  obtain ⟨hl, hu⟩ := R.q_rail_bounds
  obtain ⟨hl', hu'⟩ := arcsin_terminal_mem ha
  simp only [terminalShortArc, mem_Ioo]
  constructor
  · constructor <;> linarith
  · constructor <;> linarith only [hl, hu, ha.1, ha.2]

theorem terminal_long_angles (ha : a ∈ terminalControls) :
    (R.terminalLongArc a).start ∈ Ioo (1.192 : ℝ) 1.193 ∧
    (R.terminalLongArc a).finish ∈ Ioo (-0.314 : ℝ) (-0.313) := by
  obtain ⟨hl, hu⟩ := R.q_rail_bounds
  obtain ⟨hl', hu'⟩ := arcsin_terminal_mem ha
  rw [(R.terminal_endpoints a).2.2]
  constructor
  · simp only [terminalLongArc, mem_Ioo]
    constructor <;> linarith
  · obtain ⟨hl'', hu''⟩ := (R.terminal_short_angles ha).2
    constructor <;> linarith

theorem terminal_short_arc_bounds (ha : a ∈ terminalControls) :
    (R.terminalShortArc a).span ∈ Ioo (0 : ℝ) 1.508 ∧ 0 < (R.terminalShortArc a).xAdvance := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := R.terminal_short_angles ha
  apply arc_bounds <;> linarith [pi_gt_three]

theorem terminal_long_arc_bounds (ha : a ∈ terminalControls) :
    (R.terminalLongArc a).span ∈ Ioo (0 : ℝ) 1.508 ∧ 0 < (R.terminalLongArc a).xAdvance := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := R.terminal_long_angles ha
  apply arc_bounds <;> linarith [pi_gt_three]

theorem terminal_mean (h a : ℝ) :
    (h / a * (R.terminalShortArc a).span + h / a * (R.terminalLongArc a).span) / 2 =
      h * arcsin a / a := by
  rw [R.terminal_short_span, R.terminal_long_span]
  ring

end ODERootData

namespace Calibration

def tailMeanMultiplier : ℝ := 1 / d 0.9

theorem tailMeanMultiplier_mem : tailMeanMultiplier ∈ Ioo (0 : ℝ) 2.5 := by
  have hl : 0.4 < d 0.9 := lt_sqrt_of_sq_lt (by norm_num)
  have hp : 0 < d 0.9 := lt_trans (by norm_num) hl
  exact ⟨one_div_pos.mpr hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem arcsin_sub_le_tail {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 0.9) :
    arcsin a - arcsin b ≤ tailMeanMultiplier * (a - b) := by
  refine (convex_Icc (0 : ℝ) 0.9).image_sub_le_mul_sub_of_deriv_le
    continuous_arcsin.continuousOn ?_ ?_ b ⟨hb, hba.trans ha⟩ a ⟨hb.trans hba, ha⟩ hba
  · intro x hx
    obtain ⟨hl, hu⟩ := interior_subset hx
    exact (differentiableAt_arcsin.mpr ⟨by linarith, by linarith⟩).differentiableWithinAt
  · intro x hx
    obtain ⟨hl, hu⟩ := interior_subset hx
    rw [deriv_arcsin]
    exact one_div_le_one_div_of_le (d_pos (by norm_num : (0.9 : ℝ) ∈ Ioo 0 1))
      (sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hl hu 2) 1))

theorem circle_mean_le {r u v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hu : u / r ≤ 0.9) :
    r * (arcsin (u / r) - arcsin (v / r)) ≤ tailMeanMultiplier * (u - v) := by
  have h := arcsin_sub_le_tail (div_nonneg hv hr.le) (div_le_div_of_nonneg_right hvu hr.le) hu
  rw [← sub_div] at h
  apply (mul_le_mul_of_nonneg_left h hr.le).trans_eq
  rw [mul_left_comm, mul_div_cancel₀ _ hr.ne']

end Calibration
end DelaunayStretch
