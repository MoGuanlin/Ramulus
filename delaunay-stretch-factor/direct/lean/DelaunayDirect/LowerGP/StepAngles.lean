module

public import DelaunayDirect.LowerGP.PlanarStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real EuclideanGeometry Set

namespace Step

variable {h L a : ℝ} (S : Step h L a)
include S

theorem nextLength_sq :
    nextLength h L a ^ 2 = L ^ 2 + h ^ 2 - 2 * L * h * cos (a - turn h L a) := by
  calc
    _ = (nextLength h L a * sin (turn h L a)) ^ 2 +
        (nextLength h L a * cos (turn h L a)) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
    _ = _ := by
      rw [S.nextLength_mul_sin_turn, S.nextLength_mul_cos_turn]
      linear_combination h ^ 2 * sin_sq_add_cos_sq (a - turn h L a)

theorem boundary_sq :
    h ^ 2 = L ^ 2 + nextLength h L a ^ 2 - 2 * L * nextLength h L a * cos (turn h L a) := by
  rw [mul_assoc (2 * L), S.nextLength_mul_cos_turn, S.nextLength_sq]
  ring

end Step

private theorem angle_of_law_cos {p q r : Point} {x y z α : ℝ}
    (hpq : dist p q = x) (hrq : dist r q = y) (hrp : dist r p = z)
    (hx : 0 < x) (hy : 0 < y) (hα : α ∈ Ioo 0 (π / 2))
    (hc : z ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * cos α) :
    ∠ p q r = α := by
  refine injOn_cos ⟨angle_nonneg .., angle_le_pi ..⟩
    ⟨hα.1.le, (hα.2.trans (half_lt_self pi_pos)).le⟩ ?_
  have he := law_cos p q r
  rw [dist_comm p r, hrp, hpq, hrq, ← sq, ← sq, ← sq] at he
  exact mul_left_cancel₀ (mul_pos (mul_pos zero_lt_two hx) hy).ne'
    (sub_right_inj.mp (he.symm.trans hc))

namespace Ends

variable {P : Ends Point} {h L a b θ ν : ℝ}

theorem Active.dist_moving_fixed (E : P.Active L θ ν) (m : Side) :
    dist (P.moving m) (P.fixed m) = L := by
  cases m
  · exact E.dist_eq
  · exact (dist_comm _ _).trans E.dist_eq

theorem Active.angle_fixed (E : P.Active L θ ν) (S : Step h L a) (m : Side) :
    ∠ (P.moving m) (P.fixed m) ((P.step m h L a θ ν).moving m) = turn h L a :=
  angle_of_law_cos (E.dist_moving_fixed m) (E.new_edge_dist S m) (P.boundary_dist m S θ ν)
    S.length_pos S.nextLength_pos ⟨S.turn_pos, S.turn_lt_pi_div_two⟩ S.boundary_sq

theorem Active.angle_moving (E : P.Active L θ ν) (S : Step h L a) (m : Side) :
    ∠ (P.fixed m) (P.moving m) ((P.step m h L a θ ν).moving m) = a - turn h L a :=
  angle_of_law_cos ((dist_comm _ _).trans (E.dist_moving_fixed m)) (P.boundary_dist m S θ ν)
    (E.new_edge_dist S m) S.length_pos S.h_pos S.sub_turn_mem S.nextLength_sq

theorem Active.angle_fresh (E : P.Active L θ ν) (S : Step h L a) (m : Side) :
    ∠ (P.fixed m) ((P.step m h L a θ ν).moving m) (P.moving m) = π - a := by
  have hne : P.moving m ≠ P.fixed m :=
    dist_pos.mp ((E.dist_moving_fixed m).symm ▸ S.length_pos)
  have hs := angle_add_angle_add_angle_eq_pi ((P.step m h L a θ ν).moving m) hne.symm
  rw [E.angle_fixed S m, angle_comm _ (P.moving m), E.angle_moving S m] at hs
  linarith only [hs]

def oppositeAngle (P : Ends Point) (p : Point) : ℝ := ∠ P.A p P.B

theorem oppositeAngle_eq (P : Ends Point) (m : Side) (p : Point) :
    P.oppositeAngle p = ∠ (P.fixed m) p (P.moving m) := by
  cases m
  · exact angle_comm ..
  · rfl

theorem Active.oppositeAngle_new (E : P.Active L θ ν) (S : Step h L a) (m : Side) :
    (P.step m h L a θ ν).oppositeAngle (P.moving m) = a - turn h L a := by
  rw [oppositeAngle_eq _ m, fixed_step, E.angle_moving S m]

theorem Active.oppositeAngle_old (E : P.Active L θ ν) (S : Step h L a) (m : Side) :
    P.oppositeAngle ((P.step m h L a θ ν).moving m) = π - a := by
  rw [oppositeAngle_eq _ m, E.angle_fresh S m]

end Ends

end DelaunayDirect.LowerGP
