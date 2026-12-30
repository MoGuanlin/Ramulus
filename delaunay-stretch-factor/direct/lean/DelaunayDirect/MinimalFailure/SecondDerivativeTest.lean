module
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace DelaunayDirect.MinimalFailure.DirectionVariation
open Filter
open scoped Topology

public theorem affine_second_pos {V : ℝ} {x : ℝ → ℝ} (hV : 0 < V)
    (hd : ∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ x τ) (hxx : deriv (deriv x) 0 < 0) (A B : ℝ) :
    0 < deriv (deriv fun τ => A + τ * B - V * x τ) 0 := by
  have he : (deriv fun τ => A + τ * B - V * x τ) =ᶠ[𝓝 0] (fun τ => B - V * deriv x τ) := by
    filter_upwards [hd] with τ hτ
    exact (((hasDerivAt_mul_const B).const_add A).fun_sub (hτ.hasDerivAt.const_mul V)).deriv
  rw [he.deriv_eq, deriv_const_sub, deriv_const_mul_field]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hV hxx)

public theorem not_max_of_second_pos {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (hp : 0 < deriv (deriv f) 0) : ¬ IsLocalMax f 0 := by
  intro hm
  have hl := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hm, hl] with τ h₁ h₂
    exact le_antisymm h₁ h₂
  rw [he.deriv.deriv_eq, deriv_const', deriv_const] at hp
  exact lt_irrefl _ hp

end DelaunayDirect.MinimalFailure.DirectionVariation
