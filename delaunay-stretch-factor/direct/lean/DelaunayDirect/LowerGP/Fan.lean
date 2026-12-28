module

public import DelaunayDirect.LowerGP.StepAngles
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real EuclideanGeometry Set

def fanParam (a d : ℝ) (i : ℕ) : ℝ := a - i * d

def fanLength (L a d : ℝ) (i : ℕ) : ℝ := L * sin (fanParam a d i) / sin a

@[simp] theorem fanParam_zero (a d : ℝ) : fanParam a d 0 = a := by
  simp [fanParam]

theorem fanParam_succ (a d : ℝ) (i : ℕ) :
    fanParam a d (i + 1) = fanParam a d i - d := by
  rw [fanParam, fanParam, Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub]

namespace Step

variable {h L a : ℝ} (S : Step h L a) {i j : ℕ}
local notation "d" => turn h L a
include S

theorem fan_prefix (hj : j * d < a) (hij : i ≤ j) : i * d < a :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) S.turn_pos.le).trans_lt hj

theorem fanParam_mem (hi : i * d < a) : fanParam a d i ∈ Ioc 0 (π / 2) :=
  ⟨sub_pos.mpr hi, (sub_le_self a (mul_nonneg (Nat.cast_nonneg i) S.turn_pos.le)).trans S.a_le⟩

theorem fanLength_zero : fanLength L a d 0 = L := by
  rw [fanLength, fanParam_zero, mul_div_cancel_right₀ _ S.sin_pos.ne']

theorem fanLength_pos (hi : i * d < a) : 0 < fanLength L a d i := by
  obtain ⟨h₁, h₂⟩ := S.fanParam_mem hi
  exact div_pos (mul_pos S.length_pos
    (sin_pos_of_pos_of_lt_pi h₁ (h₂.trans_lt (half_lt_self pi_pos)))) S.sin_pos

theorem fanLength_mul_sin_turn (i : ℕ) :
    fanLength L a d i * sin d = h * sin (fanParam a d i) := by
  rw [fanLength, div_mul_eq_mul_div, mul_right_comm L, S.mul_sin_turn,
    mul_right_comm h, mul_div_cancel_right₀ _ S.sin_pos.ne']

theorem lt_fanLength_iff (hi : i * d < a) :
    h < fanLength L a d i ↔ i.succ * d < a := by
  have ha := S.fanParam_mem hi
  have hπ := neg_nonpos.mpr pi_div_two_pos.le
  rw [fanLength, lt_div_iff₀ S.sin_pos, ← S.mul_sin_turn, mul_lt_mul_iff_right₀ S.length_pos,
    strictMonoOn_sin.lt_iff_lt ⟨hπ.trans S.turn_pos.le, S.turn_lt_pi_div_two.le⟩
      ⟨hπ.trans ha.1.le, ha.2⟩, ← sub_pos, ← fanParam_succ]
  exact sub_pos

theorem fanLength_eq_h (hi : i.succ * d = a) : fanLength L a d i = h := by
  have he : fanParam a d i = d := by
    rw [← sub_eq_zero, ← fanParam_succ]
    exact sub_eq_zero.mpr hi.symm
  rw [fanLength, he, S.mul_sin_turn, mul_div_cancel_right₀ _ S.sin_pos.ne']

theorem fanStep (hi : i.succ * d < a) :
    Step h (fanLength L a d i) (fanParam a d i) := by
  have hp := S.fan_prefix hi (Nat.le_succ i)
  have ha := S.fanParam_mem hp
  exact ⟨S.h_pos, (S.lt_fanLength_iff hp).mpr hi, ha.1, ha.2⟩

theorem fanTurn (hi : i * d < a) :
    turn h (fanLength L a d i) (fanParam a d i) = d := by
  rw [turn, ← S.fanLength_mul_sin_turn, mul_div_cancel_left₀ _ (S.fanLength_pos hi).ne']
  exact arcsin_sin ((neg_nonpos.mpr pi_div_two_pos.le).trans S.turn_pos.le)
    S.turn_lt_pi_div_two.le

theorem fanNextLength (hi : i.succ * d < a) :
    nextLength h (fanLength L a d i) (fanParam a d i) = fanLength L a d (i + 1) := by
  have hs := (S.fanStep hi).nextLength_mul_sin_turn
  rw [S.fanTurn (S.fan_prefix hi (Nat.le_succ i)), ← fanParam_succ,
    ← S.fanLength_mul_sin_turn] at hs
  exact mul_right_cancel₀ (sin_pos_of_pos_of_lt_pi S.turn_pos
    (S.turn_lt_pi_div_two.trans (half_lt_self pi_pos))).ne' hs

theorem fanLength_succ_mem (hi : i.succ * d < a) :
    fanLength L a d (i + 1) ∈ Ioo (fanLength L a d i - h) (fanLength L a d i) := by
  rw [← S.fanNextLength hi]
  exact (S.fanStep hi).nextLength_mem

theorem fanLength_le (hj : j * d < a) (hij : i ≤ j) :
    fanLength L a d j ≤ fanLength L a d i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (S.fanLength_succ_mem hj).2.le.trans (ih (S.fan_prefix hj (Nat.le_succ j)))

theorem sub_le_fanLength (hi : i * d < a) : L - i * h ≤ fanLength L a d i := by
  induction i with
  | zero => simp [S.fanLength_zero]
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub]
    exact (sub_le_sub_right (ih (S.fan_prefix hi (Nat.le_succ i))) h).trans
      (S.fanLength_succ_mem hi).1.le

end Step

namespace Ends

def fan (P : Ends Point) (m : Side) (h L a θ ν : ℝ) : ℕ → Ends Point
  | 0 => P
  | i + 1 =>
    let d := turn h L a
    (fan P m h L a θ ν i).step m h (fanLength L a d i) (fanParam a d i)
      (θ + m.sign * (i * d)) ν

section

variable (P : Ends Point) (m : Side) (h L a : ℝ) (S : Step h L a) (θ ν : ℝ)
local notation "d" => turn h L a
local notation "F" => P.fan m h L a θ ν

@[simp] theorem fan_zero : F 0 = P := rfl

theorem fan_succ (i : ℕ) :
    F (i + 1) = (F i).step m h (fanLength L a d i) (fanParam a d i)
      (θ + m.sign * (i * d)) ν := rfl

@[simp] theorem fixed_fan (i : ℕ) : (F i).fixed m = P.fixed m := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fan_succ, fixed_step, ih]

variable {h L a} {i : ℕ}
include S

theorem fan_boundary_dist (hi : i.succ * d < a) :
    dist ((F (i + 1)).moving m) ((F i).moving m) = h := by
  rw [fan_succ]
  exact boundary_dist _ m (S.fanStep hi) _ _

theorem moving_fan_succ (hi : i.succ * d < a) :
    (F (i + 1)).moving m = (F i).moving m +
      displacement h (ν * (θ + m.sign * (π / 2 - a + (2 * i + 1) * d))) := by
  rw [fan_succ, moving_step, S.fanTurn (S.fan_prefix hi (Nat.le_succ i)), direction, fanParam]
  congr 2
  ring

end

namespace Active

variable {P : Ends Point} {h L a θ ν : ℝ} (E : P.Active L θ ν) (S : Step h L a)
    (m : Side) {i : ℕ}
local notation "d" => turn h L a
local notation "F" => P.fan m h L a θ ν
include E S

theorem fan (hi : i * d < a) :
    (F i).Active (fanLength L a d i) (θ + m.sign * (i * d)) ν := by
  induction i with
  | zero => simpa [S.fanLength_zero] using E
  | succ i ih =>
    have hp := S.fan_prefix hi (Nat.le_succ i)
    have he := (ih hp).step (S.fanStep hi) m
    rw [S.fanNextLength hi, S.fanTurn hp] at he
    rw [fan_succ, Nat.cast_succ, add_mul, one_mul, mul_add, ← add_assoc]
    exact he

theorem fan_angle_fixed (hi : i.succ * d < a) :
    ∠ ((F i).moving m) (P.fixed m) ((F (i + 1)).moving m) = d := by
  have hp := S.fan_prefix hi (Nat.le_succ i)
  rw [← fixed_fan P m h L a θ ν i, fan_succ,
    (E.fan S m hp).angle_fixed (S.fanStep hi) m, S.fanTurn hp]

theorem fan_last_angle (hi : i * d < a) (hne : 0 < i) :
    (F i).oppositeAngle ((F (i - 1)).moving m) = fanParam a d i := by
  cases i with
  | zero => exact (lt_irrefl _ hne).elim
  | succ i =>
    have hp := S.fan_prefix hi (Nat.le_succ i)
    rw [Nat.succ_sub_one, fan_succ, (E.fan S m hp).oppositeAngle_new (S.fanStep hi) m,
      S.fanTurn hp, fanParam_succ]

theorem fan_oppositeAngle_old (hi : i.succ * d < a) :
    (F i).oppositeAngle ((F (i + 1)).moving m) = π - fanParam a d i := by
  rw [fan_succ]
  exact (E.fan S m (S.fan_prefix hi (Nat.le_succ i))).oppositeAngle_old (S.fanStep hi) m

end Active

end Ends

end DelaunayDirect.LowerGP
