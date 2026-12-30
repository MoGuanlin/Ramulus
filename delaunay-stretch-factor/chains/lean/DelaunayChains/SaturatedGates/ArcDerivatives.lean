module

public import DelaunayChains.SaturatedGates.ArcSineRule
public import DelaunayChains.SaturatedGates.RotationDistance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology
open scoped Real

section ArcFactor

def arcLogDeriv (ω : ℝ) : ℝ := 1 / ω - Real.cot ω

variable {ω : ℝ} (hω : ω ∈ Set.Ioo 0 π)
include hω

theorem hasDerivAt_arcFactor :
    HasDerivAt arcFactor (arcFactor ω * arcLogDeriv ω) ω := by
  have hs := (Real.sin_pos_of_mem_Ioo hω).ne'
  refine ((hasDerivAt_id' ω).fun_div (Real.hasDerivAt_sin ω) hs).congr_deriv ?_
  rw [arcFactor, arcLogDeriv, Real.cot_eq_cos_div_sin]
  field_simp [hω.1.ne']

theorem hasDerivAt_arcLogDeriv :
    HasDerivAt arcLogDeriv (1 + Real.cot ω ^ 2 - 1 / ω ^ 2) ω := by
  have hs := (Real.sin_pos_of_mem_Ioo hω).ne'
  have hi := (hasDerivAt_const ω (1 : ℝ)).fun_div (hasDerivAt_id' ω) hω.1.ne'
  have hc := (Real.hasDerivAt_cos ω).fun_div (Real.hasDerivAt_sin ω) hs
  unfold arcLogDeriv
  simp_rw [Real.cot_eq_cos_div_sin]
  refine (hi.fun_sub hc).congr_deriv ?_
  field_simp [hω.1.ne']
  ring

theorem deriv_arcLogDeriv_add_sq :
    deriv arcLogDeriv ω + arcLogDeriv ω ^ 2 = 1 - 2 * arcLogDeriv ω * Real.cot ω := by
  rw [(hasDerivAt_arcLogDeriv hω).deriv, arcLogDeriv]
  ring

theorem hasDerivAt_deriv_arcFactor :
    HasDerivAt (deriv arcFactor) (arcFactor ω * (1 - 2 * arcLogDeriv ω * Real.cot ω)) ω := by
  have he : deriv arcFactor =ᶠ[𝓝 ω] fun t => arcFactor t * arcLogDeriv t := by
    filter_upwards [Ioo_mem_nhds hω.1 hω.2] with t ht
    exact (hasDerivAt_arcFactor ht).deriv
  have hd := (hasDerivAt_arcFactor hω).fun_mul
    (hasDerivAt_arcLogDeriv hω).differentiableAt.hasDerivAt
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  rw [← deriv_arcLogDeriv_add_sq hω]
  ring

theorem arcFactor_ratios :
    deriv arcFactor ω / arcFactor ω = arcLogDeriv ω ∧
    deriv (deriv arcFactor) ω / arcFactor ω = deriv arcLogDeriv ω + arcLogDeriv ω ^ 2 := by
  have hf := (arcFactor_pos hω).ne'
  rw [(hasDerivAt_arcFactor hω).deriv, (hasDerivAt_deriv_arcFactor hω).deriv,
    deriv_arcLogDeriv_add_sq hω]
  exact ⟨mul_div_cancel_left₀ _ hf, mul_div_cancel_left₀ _ hf⟩

end ArcFactor

private theorem hasDerivAt_one_add_mul (v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * v) v t := by
  simpa only [Complex.ofReal_one, one_mul] using
    ((hasDerivAt_id' t).ofReal_comp.mul_const v).const_add 1

private theorem affine_norm_derivatives (v : ℂ) :
    let s := fun t : ℝ => ‖1 + (t : ℂ) * v‖
    HasDerivAt s v.re 0 ∧ HasDerivAt (deriv s) (v.im ^ 2) 0 := by
  simpa only [Complex.zero_re, zero_add, div_one] using
    complex_norm_derivatives zero_lt_one (by simp)
      (Eventually.of_forall (hasDerivAt_one_add_mul v)) (hasDerivAt_const (0 : ℝ) v)

section Multiplier

variable (a k : ℝ)

def affineMultiplier (t : ℝ) : ℂ := 1 + (t : ℂ) * (a - Complex.I * k)

@[simp] theorem affineMultiplier_zero : affineMultiplier a k 0 = 1 := by
  simp [affineMultiplier]

theorem hasDerivAt_affineMultiplier (t : ℝ) :
    HasDerivAt (affineMultiplier a k) (a - Complex.I * k) t :=
  hasDerivAt_one_add_mul _ t

theorem tendsto_affineMultiplier : Tendsto (affineMultiplier a k) (𝓝 0) (𝓝 1) := by
  simpa only [affineMultiplier_zero] using (hasDerivAt_affineMultiplier a k 0).continuousAt.tendsto

theorem affineMultiplier_norm_derivatives :
    let s := fun t => ‖affineMultiplier a k t‖
    HasDerivAt s a 0 ∧ HasDerivAt (deriv s) (k ^ 2) 0 := by
  simpa [affineMultiplier] using affine_norm_derivatives (a - Complex.I * k)

end Multiplier

section Turn

variable (ω a k : ℝ)

def affineTurn (t : ℝ) : ℝ := ω - (affineMultiplier a k t).arg

@[simp] theorem affineTurn_zero : affineTurn ω a k 0 = ω := by
  simp [affineTurn]

theorem eventually_hasDerivAt_affineTurn :
    ∀ᶠ t in 𝓝 0, HasDerivAt (affineTurn ω a k)
      (-((a - Complex.I * k) / affineMultiplier a k t).im) t := by
  filter_upwards [(tendsto_affineMultiplier a k)
    (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)] with t ht
  have hd := (hasDerivAt_affineMultiplier a k t).clog_real ht
  unfold affineTurn
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using!
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).const_sub ω

theorem affineTurn_derivatives :
    HasDerivAt (affineTurn ω a k) k 0 ∧
    HasDerivAt (deriv (affineTurn ω a k)) (-2 * a * k) 0 := by
  have ht := eventually_hasDerivAt_affineTurn ω a k
  constructor
  · simpa using ht.self_of_nhds
  · have he : deriv (affineTurn ω a k) =ᶠ[𝓝 0]
        fun t => -((a - Complex.I * k) / affineMultiplier a k t).im :=
      ht.mono fun _ h => h.deriv
    have hq := (hasDerivAt_const (0 : ℝ) (a - Complex.I * k)).fun_div
      (hasDerivAt_affineMultiplier a k 0) (by simp)
    have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hq).neg
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    simp [Complex.mul_im]
    ring

end Turn

namespace ArcTriangle

variable (A : ArcTriangle) (a k : ℝ)

theorem eventually_hasDerivAt_affineFactor :
    let θ := affineTurn A.ω a k
    ∀ᶠ t in 𝓝 0, HasDerivAt (arcFactor ∘ θ) (deriv arcFactor (θ t) * deriv θ t) t := by
  filter_upwards [(tendsto_affineMultiplier a k).eventually A.eventually_turn,
    eventually_hasDerivAt_affineTurn A.ω a k] with t ht hd
  exact (hasDerivAt_arcFactor ht.2).differentiableAt.hasDerivAt.comp t
    hd.differentiableAt.hasDerivAt

theorem affineFactor_derivatives :
    let F := arcFactor ∘ affineTurn A.ω a k
    let g := arcLogDeriv A.ω
    HasDerivAt F (arcFactor A.ω * g * k) 0 ∧
    HasDerivAt (deriv F)
      (arcFactor A.ω * ((1 - 2 * g * Real.cot A.ω) * k ^ 2 - 2 * g * a * k)) 0 := by
  obtain ⟨h₁, h₂⟩ := affineTurn_derivatives A.ω a k
  have h₀ := (affineTurn_zero A.ω a k).symm
  refine ⟨(hasDerivAt_arcFactor A.ω_mem).comp_of_eq 0 h₁ h₀, ?_⟩
  have he := (A.eventually_hasDerivAt_affineFactor a k).mono fun _ ht => ht.deriv
  have hd := (hasDerivAt_deriv_arcFactor A.ω_mem).comp_of_eq 0 h₁ h₀
  refine ((hd.fun_mul h₂).congr_of_eventuallyEq he).congr_deriv ?_
  rw [Function.comp_apply, affineTurn_zero, (hasDerivAt_arcFactor A.ω_mem).deriv, h₁.deriv]
  ring

def affineChord (t : ℝ) : ℝ := ‖affineMultiplier a k t * A.z - A.w‖

@[simp] theorem affineChord_zero : A.affineChord a k 0 = A.ρ := by
  rw [affineChord, affineMultiplier_zero, one_mul, ρ]

theorem affineChord_eq (t : ℝ) :
    A.affineChord a k t = A.ρ * ‖1 + (t : ℂ) *
      ((-(A.X : ℂ) + Complex.I * A.T) * (a - Complex.I * k))‖ := by
  rw [affineChord, affineMultiplier, A.norm_moved_chord, mul_left_comm _ (t : ℂ)]

theorem eventually_differentiableAt_affineChord :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (A.affineChord a k) t := by
  have hd (t : ℝ) := ((hasDerivAt_affineMultiplier a k t).mul_const A.z).sub_const (A.w : ℂ)
  have hn : affineMultiplier a k 0 * A.z - A.w ≠ 0 := by
    rw [affineMultiplier_zero, one_mul]
    exact sub_ne_zero.mpr A.z_ne_w
  filter_upwards [(hd 0).continuousAt.eventually_ne hn] with t ht
  exact (hd t).differentiableAt.norm ℝ ht

theorem affineChord_derivatives :
    HasDerivAt (A.affineChord a k) (A.ρ * (-A.X * a + A.T * k)) 0 ∧
    HasDerivAt (deriv (A.affineChord a k)) (A.ρ * (A.T * a + A.X * k) ^ 2) 0 := by
  let v := (-(A.X : ℂ) + Complex.I * A.T) * (a - Complex.I * k)
  have hr : v.re = -A.X * a + A.T * k := by simp [v]
  have hi : v.im = A.T * a + A.X * k := by simp [v, add_comm]
  obtain ⟨h₁, h₂⟩ := affine_norm_derivatives v
  rw [funext (A.affineChord_eq a k), deriv_const_mul_field', ← hr, ← hi]
  exact ⟨h₁.const_mul A.ρ, h₂.const_mul A.ρ⟩

theorem affineChord_ratios :
    deriv (A.affineChord a k) 0 / A.ρ = -A.X * a + A.T * k ∧
    deriv (deriv (A.affineChord a k)) 0 / A.ρ = (A.T * a + A.X * k) ^ 2 := by
  obtain ⟨h₁, h₂⟩ := A.affineChord_derivatives a k
  rw [h₁.deriv, h₂.deriv]
  exact ⟨mul_div_cancel_left₀ _ A.ρ_pos.ne', mul_div_cancel_left₀ _ A.ρ_pos.ne'⟩

end ArcTriangle
end DelaunayChains.SaturatedGates
