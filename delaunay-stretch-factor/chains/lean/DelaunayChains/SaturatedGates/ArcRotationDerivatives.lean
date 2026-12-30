module

public import DelaunayChains.SaturatedGates.ArcAngleInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates.ArcTriangle
open Filter Topology

variable (A : ArcTriangle)

def equalArcMultiplier (t : ℝ) : ℂ := Circle.exp (-A.angleIncrement t)

@[simp] theorem equalArcMultiplier_zero : A.equalArcMultiplier 0 = 1 := by
  simp [equalArcMultiplier]

theorem eventually_hasDerivAt_equalArcMultiplier :
    ∀ᶠ t in 𝓝 0, HasDerivAt A.equalArcMultiplier
      (-deriv A.angleIncrement t • (A.equalArcMultiplier t * Complex.I)) t := by
  filter_upwards [A.eventually_hasDerivAt_angleIncrement] with t ht
  exact (hasDerivAt_circle_exp _).scomp t ht.differentiableAt.hasDerivAt.fun_neg

theorem equalArcMultiplier_derivatives :
    HasDerivAt A.equalArcMultiplier (-Complex.I * A.k) 0 ∧
      HasDerivAt (deriv A.equalArcMultiplier)
        ((-1 + Complex.I * A.Λ) * (A.k : ℂ) ^ 2) 0 := by
  obtain ⟨hε, hε₂⟩ := A.angleIncrement_derivatives
  have hv := A.eventually_hasDerivAt_equalArcMultiplier
  have h₁ : HasDerivAt A.equalArcMultiplier (-Complex.I * A.k) 0 := by
    refine hv.self_of_nhds.congr_deriv ?_
    rw [A.equalArcMultiplier_zero, one_mul, hε.deriv, Complex.real_smul, Complex.ofReal_neg]
    ring
  refine ⟨h₁, ?_⟩
  have he : deriv A.equalArcMultiplier =ᶠ[𝓝 0] fun t =>
      -deriv A.angleIncrement t • (A.equalArcMultiplier t * Complex.I) :=
    hv.mono fun _ ht => ht.deriv
  have ha := hε₂.fun_neg.fun_smul (h₁.mul_const Complex.I)
  refine (ha.congr_of_eventuallyEq he).congr_deriv ?_
  rw [A.equalArcMultiplier_zero, hε.deriv, Complex.real_smul, Complex.real_smul]
  apply Complex.ext <;> simp [pow_two]

def equalArcVector (z : ℂ) (t : ℝ) : ℂ := A.equalArcMultiplier t * z

theorem eventually_differentiableAt_equalArcVector (z : ℂ) :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (A.equalArcVector z) t :=
  A.eventually_hasDerivAt_equalArcMultiplier.mono fun _ ht =>
    (ht.mul_const z).differentiableAt

theorem equalArcVector_derivatives (z : ℂ) :
    HasDerivAt (A.equalArcVector z) (-Complex.I * A.k * z) 0 ∧
      HasDerivAt (deriv (A.equalArcVector z))
        ((-1 + Complex.I * A.Λ) * (A.k : ℂ) ^ 2 * z) 0 := by
  obtain ⟨hv, ha⟩ := A.equalArcMultiplier_derivatives
  refine ⟨hv.mul_const z, ?_⟩
  unfold equalArcVector
  rw [deriv_mul_const_field']
  exact ha.mul_const z

theorem equalArcVector_velocity (z : ℂ) :
    (deriv (A.equalArcVector z) 0).re = z.im * A.k ∧
    (deriv (A.equalArcVector z) 0).im = -(z.re * A.k) := by
  rw [(A.equalArcVector_derivatives z).1.deriv]
  simp [Complex.mul_re, Complex.mul_im, mul_comm]

theorem equalArcVector_acceleration_re (z : ℂ) :
    (deriv (deriv (A.equalArcVector z)) 0).re = -((z.re + z.im * A.Λ) * A.k ^ 2) := by
  rw [(A.equalArcVector_derivatives z).2.deriv]
  simp [pow_two]
  ring

end DelaunayChains.SaturatedGates.ArcTriangle
