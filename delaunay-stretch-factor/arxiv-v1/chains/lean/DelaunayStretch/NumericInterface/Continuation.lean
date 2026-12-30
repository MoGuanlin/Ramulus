module

public import DelaunayStretch.NumericInterface.Characteristic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real Set
open scoped Topology

def phaseGrid : Set ℝ := Icc (-0.812) 0.312

def pricePhases : Set ℝ := Icc (-0.81) 0.31

theorem pricePhases_subset_interior : pricePhases ⊆ interior phaseGrid := by
  rw [phaseGrid, interior_Icc]
  exact Icc_subset_Ioo (by norm_num) (by norm_num)

theorem pricePhases_subset_grid : pricePhases ⊆ phaseGrid :=
  pricePhases_subset_interior.trans interior_subset

theorem cos_pos_on_grid {θ : ℝ} (h : θ ∈ phaseGrid) : 0 < cos θ := by
  apply cos_pos_of_mem_Ioo
  constructor <;> linarith [h.1, h.2, one_le_pi_div_two]

def Λ (U : ℝ) (σ : ℝ → ℝ) (θ : ℝ) : ℝ := deriv (f U σ) θ / (U * cos θ)

def lambdaAt (U θ x : ℝ) : ℝ := -Fx U θ x / (U * cos θ)

def lamd (θ x l : ℝ) : ℝ := (l - d x) / x + (l - 1 / d x) * tan θ

theorem H_eq_quadratic (U θ x : ℝ) :
    H U θ x = (2 + U * sin θ) * x ^ 2 - 3 * U * cos θ * x + (1 - U * sin θ) := by
  unfold H
  ring

variable {U θ : ℝ} {σ : ℝ → ℝ}

theorem SolvesAt.Λ_eq (h : SolvesAt U σ θ) : Λ U σ θ = lambdaAt U θ (σ θ) := by
  rw [Λ, h.hasDerivAt_f.deriv, lambdaAt]

theorem SolvesAt.hasDerivAt_f_Λ (h : SolvesAt U σ θ) (hc : U * cos θ ≠ 0) :
    HasDerivAt (f U σ) (U * cos θ * Λ U σ θ) θ := by
  rw [Λ, mul_div_cancel₀ _ hc]
  exact h.hasDerivAt_f.differentiableAt.hasDerivAt

theorem hasDerivAt_Λ (h : ∀ᶠ r in 𝓝 θ, SolvesAt U σ r) (hU : U ≠ 0) (hc : cos θ ≠ 0) :
    HasDerivAt (Λ U σ) (lamd θ (σ θ) (Λ U σ θ)) θ := by
  have hx := h.self_of_nhds.1
  refine ((hasDerivAt_deriv_f h).fun_div ((hasDerivAt_cos θ).const_mul U)
    (mul_ne_zero hU hc)).congr_deriv ?_
  unfold lamd Λ Fθ
  rw [tan_eq_sin_div_cos]
  field_simp [hx.1.ne', (d_pos hx).ne']
  ring

theorem continuousOn_Λ {s : Set ℝ} (h : ∀ r ∈ s, SolvesAt U σ r)
    (hc : ∀ r ∈ s, U * cos r ≠ 0) : ContinuousOn (Λ U σ) s := by
  have hval : ContinuousOn (fun r => lambdaAt U r (σ r)) s := by
    intro r hr
    have hs := h r hr
    have hFx := hasDerivAt_Fx_comp U (hasDerivAt_id' r) hs.2.2 hs.1
    exact (hFx.neg.fun_div ((hasDerivAt_cos r).const_mul U)
      (hc r hr)).continuousAt.continuousWithinAt
  exact hval.congr fun r hr => (h r hr).Λ_eq

theorem hasDerivAt_invFunOn_Icc {g : ℝ → ℝ} {a b x m : ℝ}
    (hc : ContinuousOn g (Icc a b)) (hm : StrictMonoOn g (Icc a b))
    (hx : x ∈ Ioo a b) (hd : HasDerivAt g m x) (hne : m ≠ 0) :
    HasDerivAt (Function.invFunOn g (Icc a b)) m⁻¹ (g x) := by
  have hab := (hx.1.trans hx.2).le
  have hx' := Ioo_subset_Icc_self hx
  have him : g '' Icc a b ∈ 𝓝 (g x) := by
    rw [hc.image_Icc_of_monotoneOn hab hm.monotoneOn]
    exact Icc_mem_nhds (hm (left_mem_Icc.mpr hab) hx' hx.1)
      (hm hx' (right_mem_Icc.mpr hab) hx.2)
  have hleft := hm.injOn.leftInvOn_invFunOn
  have hi : StrictMonoOn (Function.invFunOn g (Icc a b)) (g '' Icc a b) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    rw [hleft hu, hleft hv]
    exact (hm.lt_iff_lt hu hv).mp huv
  have hcont := hi.continuousAt_of_image_mem_nhds him (by
    rw [hm.injOn.invFunOn_image Subset.rfl, hleft hx']
    exact Icc_mem_nhds hx.1 hx.2)
  exact HasDerivAt.of_local_left_inverse hcont (by rwa [hleft hx']) hne
    (Filter.eventually_of_mem him fun _ hy => Function.invFunOn_eq hy)

end DelaunayStretch.Calibration
