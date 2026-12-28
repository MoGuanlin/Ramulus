module

public import DelaunayDirect.UpperDirect.TerminalUnitTransit
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement.UnitTransit

open Real Set AffineMap
open scoped ComplexConjugate

variable {α ψ t s : ℝ} (p : UnitTransit α ψ)

theorem hasDerivAt_point (t : ℝ) : HasDerivAt p.point (p.Y - p.X) t :=
  hasDerivAt_lineMap

theorem det_velocity (t : ℝ) :
    transitDet (p.point t) (p.Y - p.X) = transitDet p.X p.Y := by
  simp only [transitDet, point, lineMap_apply_module, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul]
  ring

theorem hasDerivAt_radius (ht : t ∈ Icc 0 1) :
    HasDerivAt p.radius ((conj (p.point t) * (p.Y - p.X)).re / p.radius t) t := by
  have h := (p.hasDerivAt_point t).norm_sq.sqrt (pow_ne_zero 2 (p.radius_pos ht).ne')
  simpa only [sqrt_sq (norm_nonneg _), Complex.inner, mul_comm (p.Y - p.X),
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0), radius] using! h

theorem hasDerivAt_angle (ht : t ∈ Icc 0 1) :
    HasDerivAt p.angle (transitDet p.X p.Y / p.radius t ^ 2) t := by
  have hlog := (p.hasDerivAt_point t).clog_real (Or.inr (p.im_pos ht).ne')
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have him : ((p.Y - p.X) / p.point t).im = transitDet p.X p.Y / p.radius t ^ 2 := by
    rw [Complex.div_im, ← sub_div, ← p.det_velocity t, transitDet, radius, Complex.sq_norm,
      mul_comm (p.Y - p.X).im, mul_comm (p.Y - p.X).re]
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im, him, angle] using! h

theorem deriv_radius (ht : t ∈ Icc 0 1) :
    deriv p.radius t = (conj (p.point t) * (p.Y - p.X)).re / p.radius t :=
  (p.hasDerivAt_radius ht).deriv

theorem deriv_angle (ht : t ∈ Icc 0 1) :
    deriv p.angle t = transitDet p.X p.Y / p.radius t ^ 2 :=
  (p.hasDerivAt_angle ht).deriv

theorem radius_sq_mul_deriv_angle (ht : t ∈ Icc 0 1) :
    p.radius t ^ 2 * deriv p.angle t = transitDet p.X p.Y := by
  rw [p.deriv_angle ht, mul_div_cancel₀ _ (pow_ne_zero 2 (p.radius_pos ht).ne')]

theorem det_lt_deriv_angle (ht : t ∈ Icc 0 1) :
    transitDet p.X p.Y < deriv p.angle t := by
  rw [p.deriv_angle ht, lt_div_iff₀ (sq_pos_of_pos (p.radius_pos ht))]
  exact mul_lt_of_lt_one_right p.det_pos ((sq_lt_one_iff₀ (p.radius_pos ht).le).mpr
    ((p.radius_lt_sin ht).trans_le (sin_le_one _)))

theorem deriv_angle_pos (ht : t ∈ Icc 0 1) : 0 < deriv p.angle t :=
  p.det_pos.trans (p.det_lt_deriv_angle ht)

theorem polar_speed_sq (ht : t ∈ Icc 0 1) :
    (deriv p.radius t) ^ 2 + (p.radius t * deriv p.angle t) ^ 2 = ‖p.Y - p.X‖ ^ 2 := by
  have hr : p.radius t * deriv p.radius t = (conj (p.point t) * (p.Y - p.X)).re := by
    rw [p.deriv_radius ht, mul_div_cancel₀ _ (p.radius_pos ht).ne']
  have hφ : p.radius t * (p.radius t * deriv p.angle t) =
      (conj (p.point t) * (p.Y - p.X)).im := by
    rw [← mul_assoc, ← sq, p.radius_sq_mul_deriv_angle ht, ← p.det_velocity t, transitDet_eq_im]
  apply mul_left_cancel₀ (pow_ne_zero 2 (p.radius_pos ht).ne')
  rw [mul_add, ← mul_pow, ← mul_pow, hr, hφ, ← Complex.sq_norm_sub_sq_im, sub_add_cancel,
    norm_mul, Complex.norm_conj, mul_pow, radius]

theorem radius_mul_deriv_angle_le_dist (ht : t ∈ Icc 0 1) :
    p.radius t * deriv p.angle t ≤ dist p.Y p.X := by
  have hv := mul_pos (p.radius_pos ht) (p.deriv_angle_pos ht)
  rw [← sq_le_sq₀ hv.le p.dist_pos.le, dist_eq_norm, ← p.polar_speed_sq ht]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem unit_direction (ht : t ∈ Icc 0 1) :
    (deriv p.radius t / dist p.Y p.X) ^ 2 +
        (p.radius t * deriv p.angle t / dist p.Y p.X) ^ 2 = 1 ∧
      0 < p.radius t * deriv p.angle t / dist p.Y p.X := by
  refine ⟨?_, div_pos (mul_pos (p.radius_pos ht) (p.deriv_angle_pos ht)) p.dist_pos⟩
  rw [div_pow, div_pow, ← add_div, p.polar_speed_sq ht, ← dist_eq_norm,
    div_self (pow_ne_zero 2 p.dist_pos.ne')]

theorem polar_dot_le {A B P ε : ℝ} (ht : t ∈ Icc 0 1)
    (h : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → 0 ≤ v →
      u * (p.radius t * A) + v * B ≤ P * p.radius t + ε) :
    deriv p.radius t * A + deriv p.angle t * B ≤
      dist p.Y p.X * (P + ε / p.radius t) := by
  obtain ⟨hu, hv⟩ := p.unit_direction ht
  have hdir := h _ _ hu hv.le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ p.dist_pos] at hdir
  apply (mul_le_mul_iff_right₀ (p.radius_pos ht)).mp
  calc
    _ = deriv p.radius t * (p.radius t * A) + p.radius t * deriv p.angle t * B := by ring
    _ ≤ (P * p.radius t + ε) * dist p.Y p.X := hdir
    _ = _ := by
      rw [mul_left_comm (p.radius t), mul_add, mul_div_cancel₀ _ (p.radius_pos ht).ne']
      ring

end DelaunayDirect.TerminalRefinement.UnitTransit
