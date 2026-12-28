module

public import DelaunayDirect.UpperDirect.TerminalUnitRegularity
import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set MeasureTheory
open scoped NNReal

variable {φ α ψ b c γ t : ℝ}

private theorem half_sum_sq (φ : ℝ) :
    (sin (φ / 2) + cos (φ / 2)) ^ 2 = 1 + sin φ := by
  rw [add_sq, ← sin_two_mul, mul_div_cancel₀ _ two_ne_zero, add_right_comm, sin_sq_add_cos_sq]

private theorem half_sum_ne_zero (hφ : φ ∈ Icc 0 π) :
    sin (φ / 2) + cos (φ / 2) ≠ 0 := by
  rw [← sq_pos_iff, half_sum_sq]
  exact add_pos_of_pos_of_nonneg zero_lt_one (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)

theorem hasDerivAt_readingParam (hφ : φ ∈ Icc 0 π) :
    HasDerivAt readingParam ((1 / 2) / (1 + sin φ)) φ := by
  have h := (hasDerivAt_id' φ).div_const 2
  refine (h.sin.fun_div (h.sin.fun_add h.cos) (half_sum_ne_zero hφ)).congr_deriv ?_
  rw [half_sum_sq]
  congr 1
  linarith only [sin_sq_add_cos_sq (φ / 2)]

theorem sin_mul_deriv_readingParam (hφ : φ ∈ Icc 0 π) :
    sin φ * deriv readingParam φ = readingParam φ * (1 - readingParam φ) := by
  rw [(hasDerivAt_readingParam hφ).deriv, readingParam, one_sub_div (half_sum_ne_zero hφ),
    add_sub_cancel_left, div_mul_div_comm, ← sq, half_sum_sq, ← mul_div_assoc]
  congr 1
  conv_lhs => rw [← mul_div_cancel₀ φ two_ne_zero, sin_two_mul]
  ring

namespace UnitTransit

variable (p : UnitTransit α ψ)

theorem hasDerivAt_readingParam_comp_angle (ht : t ∈ Icc 0 1) :
    let φ := p.angle t
    let u := readingParam φ
    HasDerivAt (readingParam ∘ p.angle) (u * (1 - u) / sin φ * deriv p.angle t) t := by
  have hφ := Ioo_subset_Icc_self (p.angle_mem ht)
  dsimp only
  rw [← sin_mul_deriv_readingParam hφ, mul_div_cancel_left₀ _ (p.sin_angle_pos ht).ne']
  exact (hasDerivAt_readingParam hφ).differentiableAt.hasDerivAt.comp t
    (p.hasDerivAt_angle ht).differentiableAt.hasDerivAt

theorem hasDerivAt_fraction (ht : t ∈ Icc 0 1) :
    HasDerivAt p.fraction ((deriv p.radius t -
      cos (p.angle t) * p.fraction t * deriv p.angle t) / sin (p.angle t)) t := by
  have hs := (p.sin_angle_pos ht).ne'
  have hr := (p.hasDerivAt_radius ht).differentiableAt.hasDerivAt
  have hφ := (p.hasDerivAt_angle ht).differentiableAt.hasDerivAt
  refine (hr.fun_div hφ.sin hs).congr_deriv ?_
  unfold fraction
  field_simp

theorem sin_sq_mul_deriv_fraction (ht : t ∈ Icc 0 1) :
    sin (p.angle t) ^ 2 * deriv p.fraction t =
      sin (p.angle t) * deriv p.radius t -
        cos (p.angle t) * (p.radius t * deriv p.angle t) := by
  have hs := (p.sin_angle_pos ht).ne'
  rw [(p.hasDerivAt_fraction ht).deriv, fraction]
  field_simp

theorem sin_sq_mul_abs_deriv_fraction_le (ht : t ∈ Icc 0 1) :
    sin (p.angle t) ^ 2 * |deriv p.fraction t| ≤ dist p.Y p.X := by
  rw [← sq_le_sq₀ (mul_nonneg (sq_nonneg _) (abs_nonneg _)) p.dist_pos.le, mul_pow,
    sq_abs, ← mul_pow, p.sin_sq_mul_deriv_fraction ht, dist_eq_norm, ← p.polar_speed_sq ht]
  conv_rhs =>
    rw [← one_mul ((deriv p.radius t) ^ 2 + _), ← sin_sq_add_cos_sq (p.angle t),
      sq_add_sq_mul_sq_add_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

include p in
theorem min_sin_pos : 0 < min (sin α) (sin ψ) :=
  lt_min (sin_pos_of_pos_of_lt_pi p.pos (p.lt.trans p.lt_pi))
    (sin_pos_of_pos_of_lt_pi (p.pos.trans p.lt) p.lt_pi)

theorem abs_deriv_fraction_le (ht : t ∈ Icc 0 1) :
    |deriv p.fraction t| ≤ dist p.Y p.X / min (sin α) (sin ψ) ^ 2 := by
  have hm : min (sin α) (sin ψ) ≤ sin (p.angle t) :=
    strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
      ⟨p.pos.le, (p.lt.trans p.lt_pi).le⟩ ⟨(p.pos.trans p.lt).le, p.lt_pi.le⟩ (p.mapsTo_angle ht)
  rw [le_div_iff₀ (sq_pos_of_pos p.min_sin_pos), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.min_sin_pos.le hm 2)
    (abs_nonneg _)).trans (p.sin_sq_mul_abs_deriv_fraction_le ht)

theorem lipschitzOnWith_fraction :
    LipschitzOnWith (Real.toNNReal (dist p.Y p.X / min (sin α) (sin ψ) ^ 2))
      p.fraction (Icc 0 1) := by
  refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
    (fun _ ht => (p.hasDerivAt_fraction ht).differentiableAt) ?_
  intro t ht
  rw [← norm_toNNReal, Real.norm_eq_abs]
  exact Real.toNNReal_mono (p.abs_deriv_fraction_le ht)

theorem lipschitzOnWith_readingParam_comp_angle :
    LipschitzOnWith (Real.toNNReal (1 / 2) *
      Real.toNNReal (dist p.Y p.X ^ 2 / transitDet p.X p.Y))
      (readingParam ∘ p.angle) (Icc 0 1) :=
  lipschitzOnWith_readingParam.comp p.lipschitzOnWith_angle
    (fun _ ht => Ioo_subset_Icc_self (p.angle_mem ht))

def argumentLipschitzConstant (γ : ℝ) : ℝ≥0 :=
  let m := min (sin α) (sin ψ)
  let ω := Real.toNNReal (dist p.Y p.X ^ 2 / transitDet p.X p.Y)
  max (Real.toNNReal (1 / 2) * ω)
    (max (Real.toNNReal (2 * γ / m) * ω) (Real.toNNReal (dist p.Y p.X / m ^ 2)))

theorem lipschitzOnWith_arguments (hl : UnitLabelBounds α ψ b c) (hγ : 0 ≤ γ) :
    LipschitzOnWith (p.argumentLipschitzConstant γ) (p.arguments b c γ) (Icc 0 1) :=
  p.lipschitzOnWith_readingParam_comp_angle.prodMk
    ((p.lipschitzOnWith_unitSlope_comp_angle hl hγ).prodMk p.lipschitzOnWith_fraction)

def argumentVelocity (b c γ t : ℝ) : ℝ × ℝ × ℝ :=
  let φ := p.angle t
  let ω := deriv p.angle t
  let a := p.arguments b c γ t
  (a.1 * (1 - a.1) / sin φ * ω,
    (γ * deriv (unitLabel α ψ b c) φ - cos φ * a.2.1) / sin φ * ω,
    (deriv p.radius t - cos φ * a.2.2 * ω) / sin φ)

theorem ae_hasDerivAt_arguments (b c : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |deriv (unitLabel α ψ b c) (p.angle t)| ≤ 1 ∧
      ∀ γ : ℝ, HasDerivAt (p.arguments b c γ) (p.argumentVelocity b c γ t) t := by
  filter_upwards [p.ae_hasDerivAt_unitSlope_comp_angle b c,
    ae_restrict_mem measurableSet_Icc] with t h ht
  exact ⟨h.1, fun γ => (p.hasDerivAt_readingParam_comp_angle ht).prodMk
    ((h.2 γ).prodMk (p.hasDerivAt_fraction ht))⟩

theorem sin_smul_argumentVelocity (ht : t ∈ Icc 0 1) (b c γ : ℝ) :
    let φ := p.angle t
    let a := p.arguments b c γ t
    sin φ • p.argumentVelocity b c γ t =
      deriv p.radius t • ((0, 0, 1) : ℝ × ℝ × ℝ) +
      deriv p.angle t • (a.1 * (1 - a.1),
        γ * deriv (unitLabel α ψ b c) φ - cos φ * a.2.1, -cos φ * a.2.2) := by
  have h (u v : ℝ) : sin (p.angle t) * (u / sin (p.angle t) * v) = v * u := by
    rw [← mul_assoc, mul_div_cancel₀ _ (p.sin_angle_pos ht).ne', mul_comm]
  simp only [argumentVelocity, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    mul_zero, zero_add, mul_one, h, mul_div_cancel₀ _ (p.sin_angle_pos ht).ne',
    Prod.mk.injEq, true_and]
  ring

end UnitTransit

end DelaunayDirect.TerminalRefinement
