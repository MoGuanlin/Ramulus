module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.DerivativeTest

namespace DelaunayDirect.SaturatedTrials

open Real Filter Topology

public theorem balanced_norm_derivatives {U C u c : ℝ → ℝ} {u₂ c₂ : ℝ}
    (hU : ∀ᶠ t in 𝓝 0, HasDerivAt U (u t) t) (hC : ∀ᶠ t in 𝓝 0, HasDerivAt C (c t) t)
    (hu : HasDerivAt u u₂ 0) (hc : HasDerivAt c c₂ 0) (hp : 0 < U 0) (hz : C 0 = 0) :
    HasDerivAt (fun t => √(U t ^ 2 + C t ^ 2)) (u 0) 0 ∧
      HasDerivAt (deriv fun t => √(U t ^ 2 + C t ^ 2)) (u₂ + (c 0) ^ 2 / U 0) 0 := by
  let X := fun t => √(U t ^ 2 + C t ^ 2)
  have hx : X 0 = U 0 := by simp [X, hz, sqrt_sq hp.le]
  have hU₀ := hU.self_of_nhds
  have hC₀ := hC.self_of_nhds
  have hpos : ∀ᶠ t in 𝓝 0, 0 < U t :=
    continuousAt_const.eventually_lt hU₀.continuousAt hp
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt X ((U t * u t + C t * c t) / X t) t := by
    filter_upwards [hU, hC, hpos] with t h₁ h₂ ht
    have hs : 0 < U t ^ 2 + C t ^ 2 := by positivity
    refine (((h₁.fun_pow 2).fun_add (h₂.fun_pow 2)).sqrt hs.ne').congr_deriv ?_
    dsimp only [X]
    push_cast
    field_simp
  have hd₀ : HasDerivAt X (u 0) 0 := by
    refine hd.self_of_nhds.congr_deriv ?_
    rw [hz, zero_mul, add_zero, hx, mul_div_cancel_left₀ _ hp.ne']
  refine ⟨hd₀, ?_⟩
  have hn := (hU₀.fun_mul hu).fun_add (hC₀.fun_mul hc)
  have hq := hn.fun_div hd₀ (hx.symm ▸ hp.ne' : X 0 ≠ 0)
  refine (hq.congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)).congr_deriv ?_
  rw [hz, hx]
  field_simp
  ring

public theorem second_deriv_nonpos_of_local_max {F : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMax F x) (hc : ContinuousAt F x) : deriv (deriv F) x ≤ 0 := by
  by_contra! hp
  have hn := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : F =ᶠ[𝓝 x] fun _ => F x := by
    filter_upwards [hm, hn] with t h₁ h₂
    exact le_antisymm h₁ h₂
  rw [he.deriv.deriv_eq, deriv_const', deriv_const] at hp
  exact (lt_irrefl _) hp

end DelaunayDirect.SaturatedTrials
