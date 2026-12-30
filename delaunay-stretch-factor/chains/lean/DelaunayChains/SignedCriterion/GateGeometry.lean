module

public import DelaunayChains.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.SignedCriterion
open Real Set

@[ext] structure Gate where
  a : Pt
  b : Pt
  above : 0 < y a
  below : y b < 0

namespace Gate

variable (G : Gate) {O : Disk}

def OnCircle (O : Disk) : Prop := G.a ∈ O.circle ∧ G.b ∈ O.circle

def h : ℝ := dist G.a G.b / 2
def midX : ℝ := (x G.a + x G.b) / 2
def midY : ℝ := (y G.a + y G.b) / 2

def phi : ℝ := arcsin ((x G.b - x G.a) / dist G.a G.b)

def offset (O : Disk) : ℝ := (x O.center - G.midX) / cos G.phi

theorem length_pos : 0 < dist G.a G.b :=
  dist_pos.mpr fun he => (G.below.trans G.above).ne (congrArg y he.symm)

theorem h_pos : 0 < G.h := half_pos G.length_pos

private theorem normal_y_mem :
    (x G.b - x G.a) / dist G.a G.b ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos G.length_pos, div_lt_one G.length_pos,
    abs_sub_comm, ← sq_lt_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, dist_sq_coordinates]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (sub_pos.mpr (G.below.trans G.above)))

theorem abs_phi_lt : |G.phi| < π / 2 :=
  abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr G.normal_y_mem.1,
    arcsin_lt_pi_div_two.mpr G.normal_y_mem.2⟩

theorem cos_phi_pos : 0 < cos G.phi := cos_pos_of_mem_Ioo (abs_lt.mp G.abs_phi_lt)

theorem length_mul_sin_phi : dist G.a G.b * sin G.phi = x G.b - x G.a := by
  rw [phi, sin_arcsin G.normal_y_mem.1.le G.normal_y_mem.2.le,
    mul_div_cancel₀ _ G.length_pos.ne']

theorem length_mul_cos_phi : dist G.a G.b * cos G.phi = y G.a - y G.b := by
  apply (sq_eq_sq₀ (mul_pos G.length_pos G.cos_phi_pos).le
    (sub_pos.mpr (G.below.trans G.above)).le).mp
  rw [mul_pow, cos_sq', mul_sub, mul_one, ← mul_pow, G.length_mul_sin_phi, dist_sq_coordinates]
  ring

theorem x_a : x G.a = G.midX - G.h * sin G.phi := by
  unfold midX h
  linarith only [G.length_mul_sin_phi]

theorem x_b : x G.b = G.midX + G.h * sin G.phi := by
  unfold midX h
  linarith only [G.length_mul_sin_phi]

theorem y_a : y G.a = G.midY + G.h * cos G.phi := by
  unfold midY h
  linarith only [G.length_mul_cos_phi]

theorem y_b : y G.b = G.midY - G.h * cos G.phi := by
  unfold midY h
  linarith only [G.length_mul_cos_phi]

theorem center_x (O : Disk) : x O.center = G.midX + G.offset O * cos G.phi := by
  rw [offset, div_mul_cancel₀ _ G.cos_phi_pos.ne', add_sub_cancel]

theorem center_y (hO : G.OnCircle O) :
    y O.center = G.midY + G.offset O * sin G.phi := by
  have hd := congrArg (fun t : ℝ => t ^ 2)
    (((O.mem_circle _).mp hO.1).trans ((O.mem_circle _).mp hO.2).symm)
  simp only [dist_sq_coordinates] at hd
  have he : (y G.a - y G.b) * (y O.center - G.midY) =
      (x G.b - x G.a) * (x O.center - G.midX) := by
    unfold midX midY
    linear_combination -hd / 2
  rw [← G.length_mul_cos_phi, ← G.length_mul_sin_phi, G.center_x O, add_sub_cancel_left] at he
  apply mul_left_cancel₀ (mul_pos G.length_pos G.cos_phi_pos).ne'
  linear_combination he

theorem radius_sq (hO : G.OnCircle O) : O.radius ^ 2 = G.offset O ^ 2 + G.h ^ 2 := by
  rw [← (O.mem_circle _).mp hO.1, dist_sq_coordinates, G.x_a, G.y_a,
    G.center_x O, G.center_y hO]
  linear_combination (G.offset O ^ 2 + G.h ^ 2) * sin_sq_add_cos_sq G.phi

theorem center_height_lt (hO : G.OnCircle O) : |y O.center| < O.radius := by
  have bound (p : Pt) (hp : p ∈ O.circle) : |y p - y O.center| ≤ O.radius := by
    rw [← (O.mem_circle _).mp hp, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg,
      sq_abs, dist_sq_coordinates]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [abs_lt]
  constructor
  · linarith only [G.above, (abs_le.mp (bound G.a hO.1)).2]
  · linarith only [G.below, (abs_le.mp (bound G.b hO.2)).1]

end Gate
end DelaunayChains.SignedCriterion
