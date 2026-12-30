module

public import DelaunayChains.SaturatedGates.ArcAngle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open scoped Real

section HalfAngle

variable {ω : ℝ} (hω : ω ∈ Set.Ioo 0 π)
include hω

theorem lt_two_mul_tan_half : ω < 2 * Real.tan (ω / 2) :=
  (div_lt_iff₀' two_pos).mp (Real.lt_tan (half_pos hω.1) (div_lt_div_of_pos_right hω.2 two_pos))

theorem tan_half_pos : 0 < Real.tan (ω / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hω.1) (div_lt_div_of_pos_right hω.2 two_pos)

private theorem cos_ne_neg_one : Real.cos ω ≠ -1 := by
  rw [← Real.cos_pi]
  exact (Real.cos_lt_cos_of_nonneg_of_le_pi hω.1.le le_rfl hω.2).ne'

private theorem tan_half_mul_sin : Real.tan (ω / 2) * Real.sin ω = 1 - Real.cos ω := by
  rw [Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
    Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq ω (cos_ne_neg_one hω)]
  field_simp
  ring

theorem cot_eq_tan_half :
    Real.cot ω = (1 - Real.tan (ω / 2) ^ 2) / (2 * Real.tan (ω / 2)) := by
  rw [Real.cot_eq_cos_div_sin,
    Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq ω (cos_ne_neg_one hω),
    Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
    div_div_div_cancel_right₀ (by positivity)]

theorem one_add_cos_div_two_sin :
    (1 + Real.cos ω) / (2 * Real.sin ω) = 1 / (2 * Real.tan (ω / 2)) := by
  rw [Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq ω (cos_ne_neg_one hω),
    Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
  field_simp [(tan_half_pos hω).ne']
  ring

theorem three_sin_lt_mul_two_add_cos : 3 * Real.sin ω < ω * (2 + Real.cos ω) := by
  have hd (x : ℝ) : HasDerivAt (fun t => t * (2 + Real.cos t) - 3 * Real.sin t)
      (2 - 2 * Real.cos x - x * Real.sin x) x := by
    refine (((hasDerivAt_id' x).fun_mul ((Real.hasDerivAt_cos x).const_add 2)).fun_sub
      ((Real.hasDerivAt_sin x).const_mul 3)).congr_deriv ?_
    ring
  have hm : StrictMonoOn (fun x => x * (2 + Real.cos x) - 3 * Real.sin x) (Set.Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    have hp := mul_pos (sub_pos.mpr (lt_two_mul_tan_half hx)) (Real.sin_pos_of_mem_Ioo hx)
    rw [sub_mul, mul_assoc, tan_half_mul_sin hx] at hp
    linarith only [hp]
  apply sub_pos.mp
  simpa using hm (Set.left_mem_Icc.mpr Real.pi_pos.le) (Set.Ioo_subset_Icc_self hω) hω.1

theorem arcLogDeriv_bounds :
    Real.tan (ω / 2) / 2 < arcLogDeriv ω ∧ arcLogDeriv ω < 2 * Real.tan (ω / 2) / 3 := by
  constructor
  · have he : arcLogDeriv ω - Real.tan (ω / 2) / 2 = 1 / ω - 1 / (2 * Real.tan (ω / 2)) := by
      rw [arcLogDeriv, cot_eq_tan_half hω]
      field_simp [(tan_half_pos hω).ne', hω.1.ne']
      ring
    rw [← sub_pos, he, sub_pos]
    exact one_div_lt_one_div_of_lt hω.1 (lt_two_mul_tan_half hω)
  · have hs := Real.sin_pos_of_mem_Ioo hω
    have hw := hω.1
    rw [arcLogDeriv, Real.cot_eq_cos_div_sin]
    field_simp
    linarith only [three_sin_lt_mul_two_add_cos hω, congrArg (ω * ·) (tan_half_mul_sin hω)]

theorem arcLogDeriv_pos : 0 < arcLogDeriv ω :=
  (half_pos (tan_half_pos hω)).trans (arcLogDeriv_bounds hω).1

end HalfAngle

namespace ArcTriangle

variable (A : ArcTriangle)

theorem sin_p_le_of_angle_range (h : 1 ≤ |arcLogDeriv A.ω * Real.cot A.p|) :
    Real.sin A.p ≤ arcLogDeriv A.ω * |Real.cos A.p| := by
  rwa [Real.cot_eq_cos_div_sin, ← mul_div_assoc, abs_div, abs_mul,
    abs_of_pos A.sin_p_pos, abs_of_pos (arcLogDeriv_pos A.ω_mem),
    le_div_iff₀ A.sin_p_pos, one_mul] at h

theorem T_le_of_angle_range (h : 1 ≤ |arcLogDeriv A.ω * Real.cot A.p|) :
    let g := arcLogDeriv A.ω
    let q := Real.tan (A.ω / 2)
    A.T ≤ g + g ^ 2 / (2 * q) := by
  intro g q
  have hq : 0 < 2 * q := mul_pos two_pos (tan_half_pos A.ω_mem)
  have hs : Real.sin A.p ≤ g :=
    (A.sin_p_le_of_angle_range h).trans
      (mul_le_of_le_one_right (arcLogDeriv_pos A.ω_mem).le (Real.abs_cos_le_one _))
  have hc : Real.cot A.ω ≤ 1 / (2 * q) := by
    rw [cot_eq_tan_half A.ω_mem]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hq.le
  rw [A.T_eq_sin_cos_add]
  refine add_le_add ((mul_le_of_le_one_right A.sin_p_pos.le (Real.cos_le_one _)).trans hs) ?_
  calc
    _ ≤ Real.sin A.p ^ 2 * (1 / (2 * q)) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ ≤ g ^ 2 / (2 * q) := by
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ A.sin_p_pos.le hs 2) hq.le

theorem T_lt_tan_half (h : 1 ≤ |arcLogDeriv A.ω * Real.cot A.p|) :
    A.T < Real.tan (A.ω / 2) := by
  let q := Real.tan (A.ω / 2)
  have hq : 0 < q := tan_half_pos A.ω_mem
  have hu := (arcLogDeriv_bounds A.ω_mem).2
  calc
    A.T ≤ arcLogDeriv A.ω + arcLogDeriv A.ω ^ 2 / (2 * q) := A.T_le_of_angle_range h
    _ < 2 * q / 3 + (2 * q / 3) ^ 2 / (2 * q) :=
      add_lt_add_of_lt_of_le hu (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (arcLogDeriv_pos A.ω_mem).le hu.le 2) (mul_pos two_pos hq).le)
    _ = 8 / 9 * q := by
      field_simp
      ring
    _ < q := by linarith only [hq]

theorem angleArc_deriv_pos : 0 < deriv A.angleArc A.ω := by
  apply (div_pos_iff_of_pos_right (A.angleArc_pos A.ω_mem)).mp
  rw [A.angleArc_ratios.1]
  exact add_pos (arcLogDeriv_pos A.ω_mem) A.T_pos

theorem angleArc_second_sub :
    let g := arcLogDeriv A.ω
    let q := Real.tan (A.ω / 2)
    deriv (deriv A.angleArc) A.ω / A.angleArc A.ω - (g + A.T) / (2 * q) =
      1 - 3 * g / (2 * q) + g * q + (2 * g - q / 2) * A.T - A.T ^ 2 := by
  dsimp only
  rw [A.angleArc_ratios.2, cot_eq_tan_half A.ω_mem]
  field_simp [(tan_half_pos A.ω_mem).ne']
  ring

theorem angleArc_second_bound (h : 1 ≤ |arcLogDeriv A.ω * Real.cot A.p|) :
    let g := arcLogDeriv A.ω
    let q := Real.tan (A.ω / 2)
    0 < (q - A.T) * (q / 2 + A.T) ∧
      (q - A.T) * (q / 2 + A.T) <
        deriv (deriv A.angleArc) A.ω / A.angleArc A.ω - (g + A.T) / (2 * q) := by
  dsimp only
  have hq := tan_half_pos A.ω_mem
  obtain ⟨hl, hu⟩ := arcLogDeriv_bounds A.ω_mem
  refine ⟨mul_pos (sub_pos.mpr (A.T_lt_tan_half h)) (add_pos (half_pos hq) A.T_pos), ?_⟩
  have hc : 0 < 1 - 3 * arcLogDeriv A.ω / (2 * Real.tan (A.ω / 2)) := by
    rw [sub_pos, div_lt_one (mul_pos two_pos hq)]
    linarith only [hu]
  have hp := mul_pos (sub_pos.mpr hl) (add_pos hq (mul_pos two_pos A.T_pos))
  rw [A.angleArc_second_sub]
  linarith only [hc, hp]

def Λ : ℝ := deriv (deriv A.angleArc) A.ω / deriv A.angleArc A.ω

theorem Λ_bound (h : 1 ≤ |arcLogDeriv A.ω * Real.cot A.p|) :
    (1 + Real.cos A.ω) / (2 * Real.sin A.ω) < A.Λ := by
  obtain ⟨hp, hb⟩ := A.angleArc_second_bound h
  have hd := sub_pos.mp (hp.trans hb)
  rw [← A.angleArc_ratios.1, div_right_comm,
    div_lt_div_iff_of_pos_right (A.angleArc_pos A.ω_mem)] at hd
  rw [Λ, one_add_cos_div_two_sin A.ω_mem, lt_div_iff₀ A.angleArc_deriv_pos, one_div_mul_eq_div]
  exact hd

end ArcTriangle

end DelaunayChains.SaturatedGates
