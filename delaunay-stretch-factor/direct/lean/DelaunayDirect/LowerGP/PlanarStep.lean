module

public import DelaunayDirect.Basic
public import DelaunayDirect.LowerGP.Step
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real

theorem Side.sign_cases (m : Side) : m.sign = 1 ∨ m.sign = -1 := by
  cases m <;> simp [sign]

private theorem cos_sign_mul {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (x : ℝ) :
    cos (ν * x) = cos x := by
  rcases hν with rfl | rfl <;> simp

private theorem sin_sign_mul {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (x : ℝ) :
    sin (ν * x) = ν * sin x := by
  rcases hν with rfl | rfl <;> simp

def frame (θ ν x y : ℝ) : Point :=
  !₂[x * cos θ - y * sin θ, ν * (x * sin θ + y * cos θ)]

private theorem point_ext {p q : Point} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

theorem frame_vertical (θ ν L : ℝ) :
    frame θ ν 0 L = L • !₂[-sin θ, ν * cos θ] := by
  apply point_ext <;> simp [frame, mul_left_comm]

theorem norm_frame_sq {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (θ x y : ℝ) :
    ‖frame θ ν x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (x * cos θ - y * sin θ) ^ 2 + (ν * (x * sin θ + y * cos θ)) ^ 2 = _
  rw [mul_pow ν, sq_eq_one_iff.mpr hν, one_mul]
  linear_combination (x ^ 2 + y ^ 2) * sin_sq_add_cos_sq θ

private theorem frame_sub_smul (θ ν x y t x' y' : ℝ) :
    frame θ ν x y - t • frame θ ν x' y' = frame θ ν (x - t * x') (y - t * y') := by
  apply point_ext <;> simp [frame] <;> ring

theorem frame_turn (m : Side) (θ ν d L : ℝ) :
    frame (θ + m.sign * d) ν 0 L = frame θ ν (-(m.sign * (L * sin d))) (L * cos d) := by
  rw [frame, frame, sin_add, cos_add, sin_sign_mul m.sign_cases, cos_sign_mul m.sign_cases]
  apply point_ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

def direction (m : Side) (θ ν a d : ℝ) : ℝ := ν * (θ + m.sign * (π / 2 - a + d))

def displacement (h φ : ℝ) : Point := !₂[h * cos φ, h * sin φ]

theorem norm_displacement {h : ℝ} (hh : 0 ≤ h) (φ : ℝ) : ‖displacement h φ‖ = h := by
  apply (sq_eq_sq₀ (norm_nonneg _) hh).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (h * cos φ) ^ 2 + (h * sin φ) ^ 2 = _
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

theorem displacement_direction {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (m : Side) (h θ a d : ℝ) :
    displacement h (direction m θ ν a d) =
      frame θ ν (h * sin (a - d)) (m.sign * (h * cos (a - d))) := by
  rw [direction, show π / 2 - a + d = π / 2 - (a - d) by ring, displacement,
    cos_sign_mul hν, sin_sign_mul hν, cos_add, sin_add, cos_sign_mul m.sign_cases,
    sin_sign_mul m.sign_cases, cos_pi_div_two_sub, sin_pi_div_two_sub]
  apply point_ext <;> simp [frame] <;> ring

namespace Ends

structure Active (P : Ends Point) (L θ ν : ℝ) : Prop where
  length_pos : 0 < L
  sign : ν = 1 ∨ ν = -1
  vector : P.A - P.B = L • !₂[-sin θ, ν * cos θ]

def initial : Ends Point := ⟨!₂[0, 1], !₂[0, -1]⟩

theorem active_initial : initial.Active 2 0 1 := by
  refine ⟨zero_lt_two, Or.inl rfl, ?_⟩
  apply point_ext <;> simp [initial]
  ring

variable {P : Ends Point} {h L a θ ν : ℝ}

theorem Active.in_frame (E : P.Active L θ ν) : P.A - P.B = frame θ ν 0 L :=
  E.vector.trans (frame_vertical θ ν L).symm

theorem Active.dist_eq (E : P.Active L θ ν) : dist P.A P.B = L := by
  rw [dist_eq_norm, E.in_frame, ← sq_eq_sq₀ (norm_nonneg _) E.length_pos.le,
    norm_frame_sq E.sign, zero_pow (by decide : 2 ≠ 0), zero_add]

def step (P : Ends Point) (m : Side) (h L a θ ν : ℝ) : Ends Point :=
  P.advance m (displacement h (direction m θ ν a (turn h L a)))

@[simp] theorem fixed_step (P : Ends Point) (m : Side) (h L a θ ν : ℝ) :
    (P.step m h L a θ ν).fixed m = P.fixed m := fixed_advance ..

theorem moving_step (P : Ends Point) (m : Side) (h L a θ ν : ℝ) :
    (P.step m h L a θ ν).moving m =
      P.moving m + displacement h (direction m θ ν a (turn h L a)) := moving_advance ..

theorem boundary_dist (P : Ends Point) (m : Side) (S : Step h L a) (θ ν : ℝ) :
    dist ((P.step m h L a θ ν).moving m) (P.moving m) = h := by
  rw [dist_eq_norm, moving_step, add_sub_cancel_left, norm_displacement S.h_pos.le]

theorem sub_advance (P : Ends Point) (m : Side) (v : Point) :
    (P.advance m v).A - (P.advance m v).B = P.A - P.B - m.sign • v := by
  cases m <;> simp [advance, Side.sign, add_sub_right_comm, sub_add_eq_sub_sub]

theorem Active.step (E : P.Active L θ ν) (S : Step h L a) (m : Side) :
    (P.step m h L a θ ν).Active (nextLength h L a) (θ + m.sign * turn h L a) ν := by
  refine ⟨S.nextLength_pos, E.sign, ?_⟩
  rw [Ends.step, sub_advance, E.in_frame, displacement_direction E.sign, frame_sub_smul,
    ← frame_vertical, frame_turn, S.nextLength_mul_sin_turn, S.nextLength_mul_cos_turn,
    zero_sub, ← mul_assoc m.sign m.sign, ← sq, sq_eq_one_iff.mpr m.sign_cases, one_mul]

theorem Active.new_edge_dist (E : P.Active L θ ν) (S : Step h L a) (m : Side) :
    dist ((P.step m h L a θ ν).moving m) (P.fixed m) = nextLength h L a := by
  rw [← fixed_step P m h L a θ ν]
  have hd := (E.step S m).dist_eq
  cases m
  · exact hd
  · exact (dist_comm _ _).trans hd

def midX (P : Ends Point) : ℝ := (midpoint ℝ P.A P.B) 0

theorem midX_eq (P : Ends Point) : P.midX = (P.A 0 + P.B 0) / 2 := by
  rw [midX, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, invOf_eq_inv]
  ring

theorem midX_advance (P : Ends Point) (m : Side) (v : Point) :
    (P.advance m v).midX - P.midX = v 0 / 2 := by
  cases m <;> simp only [midX_eq, advance, PiLp.add_apply] <;> ring

theorem midX_step (P : Ends Point) (m : Side) (h L a θ ν : ℝ) :
    (P.step m h L a θ ν).midX - P.midX =
      h / 2 * cos (direction m θ ν a (turn h L a)) := by
  rw [step, midX_advance, displacement]
  simp only [Matrix.cons_val_zero]
  ring

end Ends

def det₂ (u v : Point) : ℝ := u 0 * v 1 - u 1 * v 0

def orient (p q r : Point) : ℝ := det₂ (q - p) (r - p)

theorem orient_swap_left (p q r : Point) : orient q p r = -orient p q r := by
  simp only [orient, det₂, PiLp.sub_apply]
  ring

theorem det₂_frame (θ ν x y x' y' : ℝ) :
    det₂ (frame θ ν x y) (frame θ ν x' y') = ν * (x * y' - y * x') := by
  simp only [det₂, frame, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ν * (x * y' - y * x') * sin_sq_add_cos_sq θ

namespace Ends

def upper {α : Type*} (P : Ends α) (ν : ℝ) : α := if ν = 1 then P.A else P.B

def lower {α : Type*} (P : Ends α) (ν : ℝ) : α := if ν = 1 then P.B else P.A

variable {P : Ends Point} {h L a θ ν : ℝ}

theorem orient_upper_lower (P : Ends Point) (hν : ν = 1 ∨ ν = -1) (r : Point) :
    orient (P.upper ν) (P.lower ν) r = ν * orient P.A P.B r := by
  rcases hν with rfl | rfl
  · simp [upper, lower]
  · have hn : (-1 : ℝ) ≠ 1 := (neg_one_lt_zero.trans zero_lt_one).ne
    rw [upper, lower, ite_eq_right hn, ite_eq_right hn, orient_swap_left, neg_one_mul]

theorem orient_advance (P : Ends Point) (hν : ν = 1 ∨ ν = -1) (m : Side) (v : Point) :
    orient (P.upper ν) (P.lower ν) ((P.advance m v).moving m) = ν * det₂ v (P.A - P.B) := by
  rw [orient_upper_lower P hν, moving_advance]
  congr 1
  cases m <;> simp only [moving, orient, det₂, PiLp.add_apply, PiLp.sub_apply] <;> ring

theorem Active.orient_step (E : P.Active L θ ν) (m : Side) :
    orient (P.upper ν) (P.lower ν) ((P.step m h L a θ ν).moving m) =
      L * h * sin (a - turn h L a) := by
  rw [Ends.step, orient_advance P E.sign, E.in_frame, displacement_direction E.sign,
    det₂_frame, ← mul_assoc ν ν, ← sq, sq_eq_one_iff.mpr E.sign]
  ring

theorem Active.fresh_left (E : P.Active L θ ν) (S : Step h L a) (m : Side) :
    0 < orient (P.upper ν) (P.lower ν) ((P.step m h L a θ ν).moving m) := by
  rw [E.orient_step]
  exact mul_pos (mul_pos E.length_pos S.h_pos) S.sin_sub_turn_pos

end Ends

end DelaunayDirect.LowerGP
