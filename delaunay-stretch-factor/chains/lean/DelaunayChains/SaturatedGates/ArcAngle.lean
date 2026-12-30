module

public import DelaunayChains.SaturatedGates.ArcDerivatives
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates.ArcTriangle
open Filter Topology
open scoped Real

variable (A : ArcTriangle)

def angleChord (θ : ℝ) : ℝ :=
  Real.sqrt (A.w ^ 2 + A.b ^ 2 - 2 * A.b * A.w * Real.cos θ)

def angleArc (θ : ℝ) : ℝ := A.angleChord θ * arcFactor θ

@[simp] theorem angleChord_ω : A.angleChord A.ω = A.ρ := by
  rw [angleChord, ← A.ρ_sq, Real.sqrt_sq A.ρ_pos.le]

@[simp] theorem angleArc_ω : A.angleArc A.ω = A.movingArc 1 := by
  rw [angleArc, A.angleChord_ω, A.movingArc_initial]

variable {θ ε : ℝ}

theorem angleChord_pos (hθ : θ ∈ Set.Ioo 0 π) : 0 < A.angleChord θ := by
  let B : ArcTriangle := { A with ω := θ, ω_mem := hθ }
  exact B.ρ_pos.trans_eq B.angleChord_ω.symm

theorem angleArc_pos (hθ : θ ∈ Set.Ioo 0 π) : 0 < A.angleArc θ :=
  mul_pos (A.angleChord_pos hθ) (arcFactor_pos hθ)

theorem angleChord_rotate (h : A.ω + ε ∈ Set.Ioo 0 π) :
    A.angleChord (A.ω + ε) = ‖(Circle.exp (-ε) : ℂ) * A.z - A.w‖ := by
  let B : ArcTriangle := { A with ω := A.ω + ε, ω_mem := h }
  have hz : (Circle.exp (-ε) : ℂ) * A.z = B.z := by
    change _ = (A.b : ℂ) * Circle.exp (-(A.ω + ε))
    rw [z, neg_add_rev, Circle.exp_add, Circle.coe_mul, mul_left_comm]
  rw [hz]
  exact B.angleChord_ω

theorem movingArc_rotate (h : A.ω + ε ∈ Set.Ioo 0 π) :
    A.movingArc (Circle.exp (-ε)) = A.angleArc (A.ω + ε) := by
  have ha : (Circle.exp (-ε) : ℂ).arg = -ε :=
    Circle.arg_exp (by linarith only [h.2, A.ω_mem.1]) (by linarith only [h.1, A.ω_mem.2])
  rw [movingArc, ha, sub_neg_eq_add, angleArc, A.angleChord_rotate h, mul_comm]

theorem eventually_movingArc_rotate :
    (fun ε => A.movingArc (Circle.exp (-ε))) =ᶠ[𝓝 0] fun ε => A.angleArc (A.ω + ε) := by
  have ht : Tendsto (fun ε => A.ω + ε) (𝓝 0) (𝓝 A.ω) := by
    simpa only [id_eq, add_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add A.ω
  filter_upwards [ht (Ioo_mem_nhds A.ω_mem.1 A.ω_mem.2)] with ε hε
  exact A.movingArc_rotate hε

theorem hasDerivAt_angleChord (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt A.angleChord (A.b * A.w * Real.sin θ / A.angleChord θ) θ := by
  have hd := ((Real.hasDerivAt_cos θ).const_mul (2 * A.b * A.w)).const_sub
    (A.w ^ 2 + A.b ^ 2)
  refine (hd.sqrt (Real.sqrt_pos.mp (A.angleChord_pos hθ)).ne').congr_deriv ?_
  rw [angleChord, show -(2 * A.b * A.w * -Real.sin θ) = 2 * (A.b * A.w * Real.sin θ) by ring,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

theorem angleChord_derivatives :
    HasDerivAt A.angleChord (A.ρ * A.T) A.ω ∧
    HasDerivAt (deriv A.angleChord) (A.ρ * (A.T * Real.cot A.ω - A.T ^ 2)) A.ω := by
  have h₁ := A.hasDerivAt_angleChord A.ω_mem
  constructor
  · refine h₁.congr_deriv ?_
    rw [A.angleChord_ω, A.T_eq_gate_lengths]
    field_simp [A.ρ_pos.ne']
  · have he : deriv A.angleChord =ᶠ[𝓝 A.ω] fun θ =>
        A.b * A.w * Real.sin θ / A.angleChord θ := by
      filter_upwards [Ioo_mem_nhds A.ω_mem.1 A.ω_mem.2] with θ hθ
      exact (A.hasDerivAt_angleChord hθ).deriv
    have hd := ((Real.hasDerivAt_sin A.ω).const_mul (A.b * A.w)).fun_div h₁
      (A.angleChord_pos A.ω_mem).ne'
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    rw [A.angleChord_ω, A.T_eq_gate_lengths, Real.cot_eq_cos_div_sin]
    field_simp [A.ρ_pos.ne', A.sin_ω_pos.ne']

theorem angleChord_ratios :
    deriv A.angleChord A.ω / A.ρ = A.T ∧
    deriv (deriv A.angleChord) A.ω / A.ρ = A.T * Real.cot A.ω - A.T ^ 2 := by
  obtain ⟨h₁, h₂⟩ := A.angleChord_derivatives
  rw [h₁.deriv, h₂.deriv]
  exact ⟨mul_div_cancel_left₀ _ A.ρ_pos.ne', mul_div_cancel_left₀ _ A.ρ_pos.ne'⟩

open scoped ContDiff

theorem contDiffAt_angleArc (hθ : θ ∈ Set.Ioo 0 π) : ContDiffAt ℝ ∞ A.angleArc θ := by
  have hc : ContDiffAt ℝ ∞ A.angleChord θ :=
    ((contDiffAt_const (c := A.w ^ 2 + A.b ^ 2)).sub
      ((contDiffAt_const (c := 2 * A.b * A.w)).mul Real.contDiff_cos.contDiffAt)).sqrt
        (Real.sqrt_pos.mp (A.angleChord_pos hθ)).ne'
  exact hc.mul (contDiffAt_id.div Real.contDiff_sin.contDiffAt (Real.sin_pos_of_mem_Ioo hθ).ne')

theorem hasStrictDerivAt_angleArc (hθ : θ ∈ Set.Ioo 0 π) :
    HasStrictDerivAt A.angleArc (deriv A.angleArc θ) θ :=
  (A.contDiffAt_angleArc hθ).hasStrictDerivAt_deriv (by simp)

theorem hasDerivAt_angleArc (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt A.angleArc
      (deriv A.angleChord θ * arcFactor θ + A.angleChord θ * deriv arcFactor θ) θ :=
  (A.hasDerivAt_angleChord hθ).differentiableAt.hasDerivAt.fun_mul
    (hasDerivAt_arcFactor hθ).differentiableAt.hasDerivAt

theorem angleArc_derivatives :
    let g := arcLogDeriv A.ω
    HasDerivAt A.angleArc (A.angleArc A.ω * (g + A.T)) A.ω ∧
    HasDerivAt (deriv A.angleArc) (A.angleArc A.ω *
      (1 - 2 * g * Real.cot A.ω + (2 * g + Real.cot A.ω) * A.T - A.T ^ 2)) A.ω := by
  obtain ⟨hr, hrr⟩ := A.angleChord_derivatives
  have hf := hasDerivAt_arcFactor A.ω_mem
  have hff := hasDerivAt_deriv_arcFactor A.ω_mem
  constructor
  · refine (hr.fun_mul hf).congr_deriv ?_
    rw [angleArc, A.angleChord_ω]
    ring
  · have he : deriv A.angleArc =ᶠ[𝓝 A.ω] fun θ =>
        deriv A.angleChord θ * arcFactor θ + A.angleChord θ * deriv arcFactor θ := by
      filter_upwards [Ioo_mem_nhds A.ω_mem.1 A.ω_mem.2] with θ hθ
      exact (A.hasDerivAt_angleArc hθ).deriv
    have hd := (hrr.fun_mul hf).fun_add (hr.fun_mul hff)
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    rw [hr.deriv, hf.deriv, angleArc, A.angleChord_ω]
    ring

theorem angleArc_ratios :
    let g := arcLogDeriv A.ω
    deriv A.angleArc A.ω / A.angleArc A.ω = g + A.T ∧
    deriv (deriv A.angleArc) A.ω / A.angleArc A.ω =
      1 - 2 * g * Real.cot A.ω + (2 * g + Real.cot A.ω) * A.T - A.T ^ 2 := by
  obtain ⟨h₁, h₂⟩ := A.angleArc_derivatives
  have hL := (A.angleArc_pos A.ω_mem).ne'
  dsimp only
  rw [h₁.deriv, h₂.deriv]
  exact ⟨mul_div_cancel_left₀ _ hL, mul_div_cancel_left₀ _ hL⟩

end DelaunayChains.SaturatedGates.ArcTriangle
