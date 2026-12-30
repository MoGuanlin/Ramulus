module

public import DelaunayStretch.NumericInterface.RailAngles
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set

namespace Calibration

def freezeBudget (n : ℕ) (w : ℝ) : ℝ := 2400 * (n + 1 : ℝ) * freezeDelta n w

theorem freezeBudget_eq (n : ℕ) (w : ℝ) :
    freezeBudget n w = 0.0000000024 * w := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [freezeBudget, freezeDelta, mul_assoc, mul_div_cancel₀ _ hn]
  ring

variable {n : ℕ} {w c u x y : ℝ}

theorem exists_block_error (hc : 0 < c) (hw : w ≤ c) (h : |x - y| ≤ freezeBudget n w) :
    ∃ e ∈ blockErrors, x = y + c * e := by
  refine ⟨(x - y) / c, abs_le.mp ?_, ?_⟩
  · rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    rw [freezeBudget_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  · rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel]

structure BlockError (f r : RailState) (n : ℕ) (w : ℝ) : Prop where
  width : f.h = r.h
  mean : |f.H - r.H| ≤ freezeBudget n w
  x : |f.X - r.X| ≤ freezeBudget n w
  y : |f.Y - r.Y| ≤ freezeBudget n w

def RailState.longProjection (r : RailState) (u l b B : ℝ) : ℝ :=
  r.longX u l b * sin B + r.longY u l b * cos B

def RailState.increment (a b : RailState) : RailState :=
  ⟨b.z, b.h, b.H - a.H, b.X - a.X, b.Y - a.Y⟩

theorem railFlow_increment (σ : ℝ → ℝ) (l u b : ℝ) :
    (railFlow σ l u l).increment (railFlow σ l u b) = railFlow σ l u b := by
  simp [railFlow_start, RailState.increment]

def railCell (v : ℕ → RailState) (i : ℕ) : RailState := (v i).increment (v (i + 1))

private theorem abs_increment_sub_le (a b : ℕ → ℝ) (m : ℕ) :
    |(a m - a 0) - (b m - b 0)| ≤
      ∑ i ∈ Finset.range m, |(a (i + 1) - a i) - (b (i + 1) - b i)| := by
  rw [← Finset.sum_range_sub a, ← Finset.sum_range_sub b, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem BlockError.of_cells {f r : ℕ → RailState} {m : ℕ} (hw : (f m).h = (r m).h)
    (hH : ∑ i ∈ Finset.range m, |(railCell f i).H - (railCell r i).H| ≤ freezeBudget n w)
    (hX : ∑ i ∈ Finset.range m, |(railCell f i).X - (railCell r i).X| ≤ freezeBudget n w)
    (hY : ∑ i ∈ Finset.range m, |(railCell f i).Y - (railCell r i).Y| ≤ freezeBudget n w) :
    BlockError ((f 0).increment (f m)) ((r 0).increment (r m)) n w :=
  ⟨hw, (abs_increment_sub_le (fun i => (f i).H) (fun i => (r i).H) m).trans hH,
    (abs_increment_sub_le (fun i => (f i).X) (fun i => (r i).X) m).trans hX,
    (abs_increment_sub_le (fun i => (f i).Y) (fun i => (r i).Y) m).trans hY⟩

variable {f r : RailState}

theorem BlockError.lengths (E : BlockError f (r.scale u) n w) (hc : 0 < c) (hw : w ≤ c) :
    ∃ e ∈ blockErrors, f.shortLength u = u * r.shortLength 1 + c * e ∧
      f.longLength u = u * r.longLength 1 + c * e := by
  obtain ⟨e, he, hH⟩ := exists_block_error hc hw E.mean
  refine ⟨e, he, ?_, ?_⟩
  · rw [← r.shortLength_scale, mul_one]
    simp only [RailState.shortLength, hH, E.width]
    ring
  · rw [← r.longLength_scale, mul_one]
    simp only [RailState.longLength, hH, E.width]
    ring

theorem BlockError.displacements (E : BlockError f (r.scale u) n w)
    (hc : 0 < c) (hw : w ≤ c) (l b : ℝ) :
    ∃ x ∈ blockErrors, ∃ y ∈ blockErrors,
      f.longX u l b = u * r.longX 1 l b + c * x ∧
      f.longY u l b = u * r.longY 1 l b + c * y := by
  obtain ⟨x, hx, hX⟩ := exists_block_error hc hw E.x
  obtain ⟨y, hy, hY⟩ := exists_block_error hc hw E.y
  refine ⟨x, hx, y, hy, ?_, ?_⟩
  · rw [← r.longX_scale, mul_one]
    simp only [RailState.longX, hX, E.width]
    ring
  · rw [← r.longY_scale, mul_one]
    simp only [RailState.longY, hY, E.width]
    ring

theorem RailState.switch_eq_of_width (hf : f.h = (r.scale u).h) (s t : ℝ) :
    f.switchRadius s = u * r.switchRadius s ∧ f.nextWidth s t = u * r.nextWidth s t := by
  rw [← r.switchRadius_scale, ← r.nextWidth_scale]
  simp only [RailState.switchRadius, RailState.nextWidth, hf, and_self]

end Calibration

open Calibration

namespace ODERootData

variable (R : ODERootData)

def cycleWidth (j : ℕ) : ℝ :=
  (railFlow R.sigma (-R.D) R.D R.q).h * R.railRepeat.nextWidth R.s R.t ^ j

theorem cycleWidth_zero : R.cycleWidth 0 = (railFlow R.sigma (-R.D) R.D R.q).h := by
  rw [cycleWidth, pow_zero, mul_one]

theorem cycleWidth_succ (j : ℕ) :
    R.cycleWidth (j + 1) = R.cycleWidth j * R.railRepeat.nextWidth R.s R.t := by
  rw [cycleWidth, cycleWidth, pow_succ, mul_assoc]

theorem cycleWidth_one : R.cycleWidth 1 = R.D * R.railInitial.nextWidth R.s R.t := by
  rw [cycleWidth, pow_one, ← R.railInitial_nextWidth, railFlow_eq_scale,
    RailState.nextWidth_scale]
  rfl

theorem cycleWidth_pos (j : ℕ) : 0 < R.cycleWidth j :=
  mul_pos (railWidth_pos R.sigma (-R.D) R.q R.D_mem.1) (pow_pos R.railRepeat_nextWidth.1 _)

theorem strictAnti_cycleWidth : StrictAnti R.cycleWidth := by
  apply strictAnti_nat_of_succ_lt
  intro j
  rw [R.cycleWidth_succ]
  exact mul_lt_of_lt_one_right (R.cycleWidth_pos j)
    (R.railRepeat_nextWidth.2.trans (R.ratio_mem.2.trans (by norm_num)))

theorem cycleWidth_lt_D (j : ℕ) : R.cycleWidth j < R.D := by
  apply (R.strictAnti_cycleWidth.antitone (Nat.zero_le j)).trans_lt
  rw [R.cycleWidth_zero]
  exact (railFlow_width_mem R.ode (left_mem_Icc.mpr R.neg_D_le_p) R.q_mem
    R.phase_order.1 R.D_mem.1).2

theorem cycleWidth_mem (j : ℕ) : R.cycleWidth j ∈ Ioo (0 : ℝ) 1 :=
  ⟨R.cycleWidth_pos j, (R.cycleWidth_lt_D j).trans R.D_mem.2⟩

end ODERootData

namespace LowerNumericCertificate

variable {R : ODERootData} (C : LowerNumericCertificate R)
  {f : RailState} {n j : ℕ} {u w : ℝ}
include C

theorem cycleWidth_one_mem : R.cycleWidth 1 ∈ Ioo (0 : ℝ) 0.018 := by
  rw [R.cycleWidth_one]
  exact C.initial_next_width_check

theorem cycleWidth_succ_mem (j : ℕ) :
    R.cycleWidth (j + 1) ∈ Ioo (0 : ℝ) (0.0372 * R.cycleWidth j) := by
  refine ⟨R.cycleWidth_pos _, ?_⟩
  rw [R.cycleWidth_succ, mul_comm 0.0372]
  exact mul_lt_mul_of_pos_left C.repeat_next_width_check.2 (R.cycleWidth_pos j)

theorem initial_switch (hf : f.h = (railFlow R.sigma (-R.D) R.D R.p).h) :
    f.switchRadius R.s ∈ Ioo (0.590 : ℝ) 0.593 ∧
    f.nextWidth R.s R.t = R.cycleWidth 1 ∧ R.cycleWidth 1 ∈ Ioo (0 : ℝ) 0.018 := by
  rw [railFlow_eq_scale] at hf
  obtain ⟨hr, hw⟩ := RailState.switch_eq_of_width hf R.s R.t
  rw [hr, hw, R.cycleWidth_one]
  exact ⟨C.initial_switch_radius_check, rfl, C.initial_next_width_check⟩

theorem repeat_switch (j : ℕ) (hf : f.h = (railFlow R.sigma R.q (R.cycleWidth j) R.p).h) :
    f.switchRadius R.s / R.cycleWidth j ∈ Ioo (1.260 : ℝ) 1.263 ∧
    f.nextWidth R.s R.t = R.cycleWidth (j + 1) ∧
    R.cycleWidth (j + 1) ∈ Ioo (0 : ℝ) (0.0372 * R.cycleWidth j) := by
  rw [railFlow_eq_scale] at hf
  obtain ⟨hr, hw⟩ := RailState.switch_eq_of_width hf R.s R.t
  rw [hr, mul_div_cancel_left₀ _ (R.cycleWidth_pos j).ne', hw]
  exact ⟨C.repeat_switch_radius_check, (R.cycleWidth_succ j).symm, C.cycleWidth_succ_mem j⟩

theorem initial_block
    (E : BlockError f (railFlow R.sigma (-R.D) R.D R.p) n (R.cycleWidth n)) :
    f.shortLength R.D ∈ Ioo (0.175 : ℝ) 0.177 ∧
    f.longLength R.D ∈ Ioo (0 : ℝ) 0.89 ∧
    f.longX R.D (-R.D) R.p ∈ Ioo (0.830 : ℝ) 0.831 := by
  rw [railFlow_eq_scale] at E
  have hw := (R.cycleWidth_mem n).2.le
  obtain ⟨e, he, hS, hL⟩ := E.lengths zero_lt_one hw
  obtain ⟨x, hx, _, _, hX, _⟩ := E.displacements zero_lt_one hw (-R.D) R.p
  rw [hS, hL, hX, one_mul, one_mul]
  exact ⟨C.initial_short_length_check e he, C.initial_long_length_check e he,
    C.initial_long_x_check x hx⟩

theorem repeat_lengths (hu : 0 < u) (hw : w ≤ u)
    (E : BlockError f (R.railRepeat.scale u) n w) :
    0.0435 * u < f.shortLength u ∧ f.longLength u ∈ Ioo (0 : ℝ) (0.395 * u) := by
  obtain ⟨e, he, hS, hL⟩ := E.lengths hu hw
  obtain ⟨h₁, h₂⟩ := C.repeat_long_length_check e he
  rw [hS, hL, ← mul_add, ← mul_add, mul_comm 0.0435, mul_comm 0.395]
  exact ⟨mul_lt_mul_of_pos_left (C.repeat_short_length_check e he) hu,
    mul_pos hu h₁, mul_lt_mul_of_pos_left h₂ hu⟩

theorem repeat_long_projection (hu : 0 < u) (hw : w ≤ u)
    (E : BlockError f (R.railRepeat.scale u) n w) :
    0.263 * u < f.longProjection u R.q R.p 0.15 := by
  obtain ⟨x, hx, y, hy, hX, hY⟩ := E.displacements hu hw R.q R.p
  rw [mul_comm 0.263]
  apply (mul_lt_mul_of_pos_left (C.repeat_long_projection_check x hx y hy) hu).trans_eq
  simp only [RailState.longProjection, hX, hY, mul_add, ← mul_assoc]

theorem repeat_block (hj : j ≤ n)
    (E : BlockError f (railFlow R.sigma R.q (R.cycleWidth j) R.p) n (R.cycleWidth n)) :
    let u := R.cycleWidth j
    0.0435 * u < f.shortLength u ∧ f.longLength u ∈ Ioo (0 : ℝ) (0.395 * u) ∧
      0.263 * u < f.longProjection u R.q R.p 0.15 := by
  rw [railFlow_eq_scale] at E
  have hu := R.cycleWidth_pos j
  have hw := R.strictAnti_cycleWidth.antitone hj
  obtain ⟨hS, hL⟩ := C.repeat_lengths hu hw E
  exact ⟨hS, hL, C.repeat_long_projection hu hw E⟩

end LowerNumericCertificate

end DelaunayStretch
