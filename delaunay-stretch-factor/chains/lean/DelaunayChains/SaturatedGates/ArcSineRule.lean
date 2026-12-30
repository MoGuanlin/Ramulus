module

public import DelaunayChains.SaturatedGates.ArcTriangle
import Mathlib.Analysis.Complex.Angle
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates.ArcTriangle
open scoped Real EuclideanGeometry

variable (A : ArcTriangle)

def p : ℝ := ∠ (0 : ℂ) (A.w : ℂ) A.z

def χ : ℝ := A.p + A.ω

def ρ : ℝ := ‖A.z - A.w‖

theorem ρ_pos : 0 < A.ρ := norm_pos_iff.mpr (sub_ne_zero.mpr A.z_ne_w)

theorem noncollinear : ¬Collinear ℝ ({A.z, 0, (A.w : ℂ)} : Set ℂ) := by
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, A.angle_z]
  simp only [A.z_ne_zero, Complex.ofReal_ne_zero.mpr A.w_pos.ne', A.ω_mem.1.ne',
    A.ω_mem.2.ne, or_self, not_false_eq_true]

theorem p_mem : A.p ∈ Set.Ioo 0 π := by
  have h : ¬Collinear ℝ ({0, (A.w : ℂ), A.z} : Set ℂ) := by
    rw [Set.pair_comm, Set.insert_comm]
    exact A.noncollinear
  exact ⟨EuclideanGeometry.angle_pos_of_not_collinear h,
    EuclideanGeometry.angle_lt_pi_of_not_collinear h⟩

theorem angle_at_z : ∠ (A.w : ℂ) A.z 0 = π - A.χ := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (A.w : ℂ) A.z_ne_zero.symm
  rw [A.angle_z, add_comm A.ω] at h
  exact eq_sub_iff_add_eq'.mpr h

theorem χ_mem : A.χ ∈ Set.Ioo 0 π := by
  have h : ¬Collinear ℝ ({(A.w : ℂ), A.z, 0} : Set ℂ) := by
    rw [Set.insert_comm, Set.pair_comm]
    exact A.noncollinear
  have hz := EuclideanGeometry.angle_pos_of_not_collinear h
  rw [A.angle_at_z] at hz
  exact ⟨add_pos A.p_mem.1 A.ω_mem.1, sub_pos.mp hz⟩

theorem sin_p_pos : 0 < Real.sin A.p := Real.sin_pos_of_mem_Ioo A.p_mem

theorem sin_ω_pos : 0 < Real.sin A.ω := Real.sin_pos_of_mem_Ioo A.ω_mem

theorem sin_χ_pos : 0 < Real.sin A.χ := Real.sin_pos_of_mem_Ioo A.χ_mem

theorem sine_rule :
    A.b / Real.sin A.p = A.ρ / Real.sin A.ω ∧
    A.ρ / Real.sin A.ω = A.w / Real.sin A.χ := by
  have hd : dist (A.w : ℂ) A.z = A.ρ := (dist_comm _ _).trans (dist_eq_norm _ _)
  constructor
  · have h := EuclideanGeometry.law_sin (0 : ℂ) (A.w : ℂ) A.z
    rw [hd, A.angle_z, dist_zero_right, A.norm_z] at h
    rw [div_eq_div_iff A.sin_p_pos.ne' A.sin_ω_pos.ne', mul_comm A.b, mul_comm A.ρ]
    exact h.symm
  · have h := EuclideanGeometry.law_sin A.z (0 : ℂ) (A.w : ℂ)
    rw [A.angle_z, dist_zero_left, Complex.norm_of_nonneg A.w_pos.le,
      A.angle_at_z, Real.sin_pi_sub, hd] at h
    rw [div_eq_div_iff A.sin_ω_pos.ne' A.sin_χ_pos.ne', mul_comm A.ρ, mul_comm A.w]
    exact h.symm

theorem b_div_ρ : A.b / A.ρ = Real.sin A.p / Real.sin A.ω :=
  (div_eq_div_iff_div_eq_div' A.sin_p_pos.ne' A.ρ_pos.ne').mp A.sine_rule.1

theorem movingArc_initial : A.movingArc 1 = A.ρ * arcFactor A.ω :=
  A.movingArc_one.trans (mul_comm _ _)

def T : ℝ := A.b * Real.sin A.χ / A.ρ

def X : ℝ := A.b * Real.cos A.χ / A.ρ

theorem T_pos : 0 < A.T := div_pos (mul_pos A.b_pos A.sin_χ_pos) A.ρ_pos

theorem T_eq_sines : A.T = Real.sin A.p / Real.sin A.ω * Real.sin A.χ := by
  rw [T, mul_div_right_comm, A.b_div_ρ]

theorem X_eq_sin_cos : A.X = Real.sin A.p / Real.sin A.ω * Real.cos A.χ := by
  rw [X, mul_div_right_comm, A.b_div_ρ]

theorem one_add_X : 1 + A.X = A.T * Real.cot A.p := by
  have h := Real.sin_sub A.χ A.p
  rw [show A.χ - A.p = A.ω from add_sub_cancel_left _ _] at h
  rw [A.X_eq_sin_cos, A.T_eq_sines, Real.cot_eq_cos_div_sin]
  field_simp [A.sin_ω_pos.ne', A.sin_p_pos.ne']
  linear_combination h

theorem X_mul_cot : A.X * Real.cot A.p = Real.cot A.ω - A.T := by
  have h := Real.cos_sub A.χ A.p
  rw [show A.χ - A.p = A.ω from add_sub_cancel_left _ _] at h
  rw [A.X_eq_sin_cos, A.T_eq_sines, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  field_simp [A.sin_ω_pos.ne', A.sin_p_pos.ne']
  linear_combination -h

theorem arg_chord : (A.z - A.w).arg = A.p - π := by
  have hi : (A.z - A.w).im < 0 := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using A.z_im_neg
  have ha := neg_lt_iff_pos_add.mp (Complex.neg_pi_lt_arg (A.z - A.w))
  rw [p, EuclideanGeometry.angle_comm, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    zero_sub, Complex.angle_eq_abs_arg (sub_ne_zero.mpr A.z_ne_w)
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr A.w_pos.ne')),
    div_neg, ← neg_div, Complex.arg_div_ofReal _ A.w_pos,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hi, abs_of_pos ha, add_sub_cancel_right]

theorem arg_z_div_chord : (A.z / (A.z - A.w)).arg = π - A.χ := by
  have ha := Complex.arg_div_coe_angle A.z_ne_zero (sub_ne_zero.mpr A.z_ne_w)
  rw [A.arg_z, A.arg_chord, ← Real.Angle.coe_sub,
    show -A.ω - (A.p - π) = π - A.χ by rw [χ]; ring,
    Complex.arg_coe_angle_eq_iff_eq_toReal] at ha
  exact ha.trans (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans (sub_pos.mpr A.χ_mem.2), sub_le_self _ A.χ_mem.1.le⟩)

theorem z_div_chord : A.z / (A.z - A.w) = -(A.X : ℂ) + Complex.I * A.T := by
  apply Complex.ext
  · rw [← Complex.norm_mul_cos_arg, norm_div, A.norm_z, A.arg_z_div_chord, Real.cos_pi_sub]
    simp
    rw [X, ρ, mul_div_right_comm]
  · rw [← Complex.norm_mul_sin_arg, norm_div, A.norm_z, A.arg_z_div_chord, Real.sin_pi_sub]
    simp
    rw [T, ρ, mul_div_right_comm]

theorem norm_moved_chord (δ : ℂ) :
    ‖(1 + δ) * A.z - A.w‖ = A.ρ * ‖1 + (-(A.X : ℂ) + Complex.I * A.T) * δ‖ := by
  rw [← A.z_div_chord, ρ, ← norm_mul, mul_add, mul_one, ← mul_assoc,
    mul_div_cancel₀ A.z (sub_ne_zero.mpr A.z_ne_w)]
  congr 1
  ring

theorem ρ_sq : A.ρ ^ 2 = A.w ^ 2 + A.b ^ 2 - 2 * A.b * A.w * Real.cos A.ω := by
  rw [ρ, Complex.norm_sub_sq_eq_norm_sq_add_norm_sq_sub, A.norm_z,
    Complex.norm_of_nonneg A.w_pos.le, A.arg_z, Complex.arg_ofReal_of_nonneg A.w_pos.le,
    sub_zero, Real.cos_neg, add_comm (A.b ^ 2)]

theorem T_eq_gate_lengths : A.T = A.b * A.w * Real.sin A.ω / A.ρ ^ 2 := by
  have h := (div_eq_div_iff A.sin_ω_pos.ne' A.sin_χ_pos.ne').mp A.sine_rule.2
  rw [T, sq, mul_assoc A.b A.w, ← h, mul_left_comm A.b A.ρ,
    mul_div_mul_left _ _ A.ρ_pos.ne']

theorem T_eq_sin_cos_add :
    A.T = Real.sin A.p * Real.cos A.p + Real.sin A.p ^ 2 * Real.cot A.ω := by
  rw [A.T_eq_sines, χ, Real.sin_add, Real.cot_eq_cos_div_sin]
  field_simp [A.sin_ω_pos.ne']
  ring

end DelaunayChains.SaturatedGates.ArcTriangle
