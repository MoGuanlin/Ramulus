module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

structure Step (h L a : ℝ) : Prop where
  h_pos : 0 < h
  h_lt : h < L
  a_pos : 0 < a
  a_le : a ≤ π / 2

def turn (h L a : ℝ) : ℝ := arcsin (h * sin a / L)

def nextLength (h L a : ℝ) : ℝ := L * cos (turn h L a) - h * cos a

def loss (h L a : ℝ) : ℝ := L - nextLength h L a

namespace Step

variable {h L a : ℝ} (S : Step h L a)
include S

theorem length_pos : 0 < L := S.h_pos.trans S.h_lt

theorem sin_pos : 0 < sin a :=
  sin_pos_of_pos_of_lt_pi S.a_pos (S.a_le.trans_lt (half_lt_self pi_pos))

private theorem ratio_mem : h * sin a / L ∈ Ioo 0 (sin a) := by
  refine ⟨div_pos (mul_pos S.h_pos S.sin_pos) S.length_pos, (div_lt_iff₀ S.length_pos).mpr ?_⟩
  rw [mul_comm (sin a)]
  exact mul_lt_mul_of_pos_right S.h_lt S.sin_pos

theorem turn_pos : 0 < turn h L a := arcsin_pos.mpr S.ratio_mem.1

theorem turn_lt : turn h L a < a :=
  (arcsin_lt_iff_lt_sin' ⟨(neg_lt_zero.mpr pi_div_two_pos).trans S.a_pos, S.a_le⟩).mpr
    S.ratio_mem.2

theorem turn_lt_pi_div_two : turn h L a < π / 2 := S.turn_lt.trans_le S.a_le

theorem sub_turn_mem : a - turn h L a ∈ Ioo 0 (π / 2) :=
  ⟨sub_pos.mpr S.turn_lt, (sub_lt_self a S.turn_pos).trans_le S.a_le⟩

theorem sin_sub_turn_pos : 0 < sin (a - turn h L a) :=
  sin_pos_of_pos_of_lt_pi S.sub_turn_mem.1 (S.sub_turn_mem.2.trans (half_lt_self pi_pos))

theorem mul_sin_turn : L * sin (turn h L a) = h * sin a := by
  have hx := S.ratio_mem
  rw [turn, sin_arcsin (neg_one_lt_zero.trans hx.1).le (hx.2.le.trans (sin_le_one a)),
    mul_div_cancel₀ _ S.length_pos.ne']

theorem nextLength_mul_sin : nextLength h L a * sin a = L * sin (a - turn h L a) := by
  rw [nextLength, sin_sub]
  linear_combination cos a * S.mul_sin_turn

theorem nextLength_mul_sin_turn :
    nextLength h L a * sin (turn h L a) = h * sin (a - turn h L a) := by
  rw [nextLength, sin_sub]
  linear_combination cos (turn h L a) * S.mul_sin_turn

theorem nextLength_mul_cos_turn :
    nextLength h L a * cos (turn h L a) = L - h * cos (a - turn h L a) := by
  rw [nextLength, cos_sub]
  linear_combination L * sin_sq_add_cos_sq (turn h L a) - sin (turn h L a) * S.mul_sin_turn

theorem cos_half_turn_pos : 0 < cos (turn h L a / 2) :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (half_pos S.turn_pos),
    (half_lt_self S.turn_pos).trans S.turn_lt_pi_div_two⟩

omit S in
private theorem one_sub_cos {d : ℝ} (hc : 0 < cos (d / 2)) :
    1 - cos d = sin d * tan (d / 2) := by
  apply mul_right_cancel₀ hc.ne'
  rw [mul_assoc, tan_mul_cos hc.ne']
  have e := cos_sub d (d / 2)
  rw [sub_half] at e
  linarith only [e]

theorem loss_eq_tan :
    loss h L a = h * (cos a + sin a * tan (turn h L a / 2)) := by
  calc
    loss h L a = h * cos a + L * (1 - cos (turn h L a)) := by
      rw [loss, nextLength]
      ring
    _ = _ := by
      rw [one_sub_cos S.cos_half_turn_pos, ← mul_assoc L, S.mul_sin_turn]
      ring

theorem loss_eq_cos :
    loss h L a = h * (cos (a - turn h L a / 2) / cos (turn h L a / 2)) := by
  rw [S.loss_eq_tan, ← mul_div_assoc, eq_div_iff S.cos_half_turn_pos.ne', cos_sub,
    mul_assoc h, add_mul, mul_assoc (sin a), tan_mul_cos S.cos_half_turn_pos.ne']

theorem mul_cos_lt_loss : h * cos a < loss h L a := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos S.turn_pos)
    ((half_lt_self S.turn_pos).trans S.turn_lt_pi_div_two)
  rw [S.loss_eq_tan]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos S.sin_pos ht)) S.h_pos

theorem loss_mem : loss h L a ∈ Ioo 0 h := by
  have h₀ := half_pos S.turn_pos
  have h₁ : turn h L a / 2 < a - turn h L a / 2 := by linarith only [S.turn_lt]
  have h₂ := (sub_lt_self a h₀).trans_le S.a_le
  have h₃ := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (h₀.trans h₁), h₂⟩
  rw [S.loss_eq_cos]
  exact ⟨mul_pos S.h_pos (div_pos h₃ S.cos_half_turn_pos),
    mul_lt_of_lt_one_right S.h_pos ((div_lt_one S.cos_half_turn_pos).mpr
      (cos_lt_cos_of_nonneg_of_le_pi_div_two h₀.le h₂.le h₁))⟩

theorem nextLength_mem : nextLength h L a ∈ Ioo (L - h) L := by
  obtain ⟨h₁, h₂⟩ := S.loss_mem
  exact ⟨sub_lt_comm.mp h₂, sub_pos.mp h₁⟩

theorem nextLength_pos : 0 < nextLength h L a :=
  (sub_pos.mpr S.h_lt).trans S.nextLength_mem.1

end Step

inductive Side
  | A
  | B

def Side.sign : Side → ℝ
  | .A => -1
  | .B => 1

structure Ends (α : Type*) where
  A : α
  B : α

namespace Ends

variable {α : Type*}

def moving (P : Ends α) : Side → α
  | .A => P.A
  | .B => P.B

def fixed (P : Ends α) : Side → α
  | .A => P.B
  | .B => P.A

def advance [Add α] (P : Ends α) (m : Side) (v : α) : Ends α :=
  match m with
  | .A => ⟨P.A + v, P.B⟩
  | .B => ⟨P.A, P.B + v⟩

@[simp] theorem moving_advance [Add α] (P : Ends α) (m : Side) (v : α) :
    (P.advance m v).moving m = P.moving m + v := by cases m <;> rfl

@[simp] theorem fixed_advance [Add α] (P : Ends α) (m : Side) (v : α) :
    (P.advance m v).fixed m = P.fixed m := by cases m <;> rfl

variable (H : Ends ℝ)

def mean : ℝ := (H.A + H.B) / 2

def slack (L : ℝ) : ℝ := L - (H.A - H.B)

theorem mean_advance (m : Side) (h : ℝ) :
    (H.advance m h).mean - H.mean = h / 2 := by
  cases m <;> simp only [mean, advance] <;> ring

theorem slack_advance (m : Side) (h L a : ℝ) :
    (H.advance m h).slack (nextLength h L a) - H.slack L = m.sign * h - loss h L a := by
  cases m <;> simp only [slack, advance, Side.sign, loss] <;> ring

end Ends

end DelaunayDirect.LowerGP
