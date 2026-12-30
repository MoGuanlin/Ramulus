module

public import DelaunayChains.SaturatedGates.ArcDerivatives
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates.ArcTriangle
open Filter Topology

variable (A : ArcTriangle) (a k : ℝ)

def affineArc (t : ℝ) : ℝ := A.movingArc (affineMultiplier a k t)

@[simp] theorem affineArc_zero : A.affineArc a k 0 = A.movingArc 1 := by
  rw [affineArc, affineMultiplier_zero]

theorem movingArc_one_pos : 0 < A.movingArc 1 := by
  rw [A.movingArc_initial]
  exact mul_pos A.ρ_pos (arcFactor_pos A.ω_mem)

def affineArcVelocity : ℝ :=
  A.movingArc 1 * (-A.X * a + (A.T + arcLogDeriv A.ω) * k)

theorem eventually_hasDerivAt_affineArc :
    let F := arcFactor ∘ affineTurn A.ω a k
    let r := A.affineChord a k
    ∀ᶠ t in 𝓝 0, HasDerivAt (A.affineArc a k)
      (deriv F t * r t + F t * deriv r t) t := by
  filter_upwards [A.eventually_hasDerivAt_affineFactor a k,
    A.eventually_differentiableAt_affineChord a k] with t hf hr
  exact hf.differentiableAt.hasDerivAt.fun_mul hr.hasDerivAt

theorem affineArc_derivatives :
    let g := arcLogDeriv A.ω
    HasDerivAt (A.affineArc a k) (A.affineArcVelocity a k) 0 ∧
    HasDerivAt (deriv (A.affineArc a k)) (A.movingArc 1 *
      ((A.T * a + A.X * k) ^ 2 + 2 * g * k * (-A.X * a + A.T * k) +
        (1 - 2 * g * Real.cot A.ω) * k ^ 2 - 2 * g * a * k)) 0 := by
  obtain ⟨hf, hff⟩ := A.affineFactor_derivatives a k
  obtain ⟨hr, hrr⟩ := A.affineChord_derivatives a k
  constructor
  · refine (hf.fun_mul hr).congr_deriv ?_
    rw [Function.comp_apply, affineTurn_zero, affineChord_zero, affineArcVelocity,
      A.movingArc_initial]
    ring
  · have he := (A.eventually_hasDerivAt_affineArc a k).mono fun _ ht => ht.deriv
    have hd := (hff.fun_mul hr).fun_add (hf.fun_mul hrr)
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    rw [hf.deriv, hr.deriv, Function.comp_apply, affineTurn_zero, affineChord_zero,
      A.movingArc_initial]
    ring

theorem affineArc_derivatives_of_eventuallyEq {L : ℝ → ℝ}
    (he : L =ᶠ[𝓝 0] A.affineArc a k) :
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ L t) ∧
    HasDerivAt L (A.affineArcVelocity a k) 0 ∧
    HasDerivAt (deriv L) (deriv (deriv (A.affineArc a k)) 0) 0 := by
  obtain ⟨h₁, h₂⟩ := A.affineArc_derivatives a k
  refine ⟨?_, h₁.congr_of_eventuallyEq he,
    h₂.differentiableAt.hasDerivAt.congr_of_eventuallyEq he.deriv⟩
  filter_upwards [he.eventuallyEq_nhds, A.eventually_hasDerivAt_affineArc a k] with t ht hd
  exact (hd.congr_of_eventuallyEq ht).differentiableAt

theorem affineArc_ratios :
    let L := A.affineArc a k
    let g := arcLogDeriv A.ω
    deriv L 0 / L 0 = -A.X * a + (A.T + g) * k ∧
    deriv (deriv L) 0 / L 0 =
      (A.T * a + A.X * k) ^ 2 + 2 * g * k * (-A.X * a + A.T * k) +
        (1 - 2 * g * Real.cot A.ω) * k ^ 2 - 2 * g * a * k := by
  obtain ⟨h₁, h₂⟩ := A.affineArc_derivatives a k
  dsimp only
  rw [h₁.deriv, h₂.deriv, affineArc_zero, affineArcVelocity]
  exact ⟨mul_div_cancel_left₀ _ A.movingArc_one_pos.ne',
    mul_div_cancel_left₀ _ A.movingArc_one_pos.ne'⟩

theorem affineArc_second_mixed :
    let L := A.affineArc a k
    let g := arcLogDeriv A.ω
    deriv (deriv L) 0 / L 0 = (A.T * a + A.X * k) ^ 2 -
      2 * g * Real.cot A.p * (A.T * a + A.X * k) * k + k ^ 2 := by
  intro L g
  rw [(A.affineArc_ratios a k).2]
  linear_combination -2 * g * a * k * A.one_add_X + 2 * g * k ^ 2 * A.X_mul_cot

theorem affineArc_second_completed :
    let L := A.affineArc a k
    let g := arcLogDeriv A.ω
    deriv (deriv L) 0 / L 0 =
      (A.T * a + (A.X - g * Real.cot A.p) * k) ^ 2 +
        (1 - g ^ 2 * Real.cot A.p ^ 2) * k ^ 2 := by
  dsimp only
  rw [A.affineArc_second_mixed]
  ring

theorem affineArc_second_scaling :
    deriv (deriv (A.affineArc a 0)) 0 = A.movingArc 1 * (A.T * a) ^ 2 := by
  rw [(A.affineArc_derivatives a 0).2.deriv]
  simp

theorem affineArc_second_pos (h : |arcLogDeriv A.ω * Real.cot A.p| < 1 ∨ k = 0)
    (hv : a ≠ 0 ∨ k ≠ 0) : 0 < deriv (deriv (A.affineArc a k)) 0 := by
  by_cases hk : k = 0
  · rw [hk, A.affineArc_second_scaling]
    have ha := hv.resolve_right fun hne => hne hk
    exact mul_pos A.movingArc_one_pos (sq_pos_iff.mpr (mul_ne_zero A.T_pos.ne' ha))
  · have hc := (sq_lt_one_iff_abs_lt_one _).mpr (h.resolve_right hk)
    rw [mul_pow] at hc
    have hL : 0 < A.affineArc a k 0 := (A.affineArc_zero a k).symm ▸ A.movingArc_one_pos
    rw [← div_pos_iff_of_pos_right hL, A.affineArc_second_completed]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hc) (sq_pos_iff.mpr hk))

theorem affineArc_second_nonneg (h : |arcLogDeriv A.ω * Real.cot A.p| < 1 ∨ k = 0) :
    0 ≤ deriv (deriv (A.affineArc a k)) 0 := by
  by_cases hk : k = 0
  · rw [hk, A.affineArc_second_scaling]
    exact mul_nonneg A.movingArc_one_pos.le (sq_nonneg _)
  · exact (A.affineArc_second_pos a k h (Or.inr hk)).le

end DelaunayChains.SaturatedGates.ArcTriangle
