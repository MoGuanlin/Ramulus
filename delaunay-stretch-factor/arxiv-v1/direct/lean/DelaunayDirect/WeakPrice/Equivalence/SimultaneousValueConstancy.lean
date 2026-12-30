module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueFluxIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

variable {k : ℕ} {r : ℝ}

section TimeIntegration

variable {F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ}
    {φ : (Fin (k + k) → ℝ) → ℝ} {a b : ℝ}
    (hF : ∀ t ∈ Icc 0 1, ∀ x ∈ realBox k r, ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : ContDiff ℝ ∞ φ)

include hF hφ

theorem integrableOn_deriv_jacobianIntegrand_cylinder :
    IntegrableOn (fun p : ℝ × (Fin (k + k) → ℝ) =>
      deriv (fun s => jacobianIntegrand F φ s p.2) p.1) (Icc 0 1 ×ˢ realBox k r) :=
  (continuousOn_deriv_jacobianIntegrand hF hφ).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem intervalIntegral_deriv_jacobianIntegrand_eq_sub (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) {x : Fin (k + k) → ℝ} (hx : x ∈ realBox k r) :
    (∫ t in a..b, deriv (fun s => jacobianIntegrand F φ s x) t) =
      jacobianIntegrand F φ b x - jacobianIntegrand F φ a x := by
  have hc : ContinuousOn (deriv (fun s => jacobianIntegrand F φ s x)) (uIcc a b) :=
    (continuousOn_deriv_jacobianIntegrand hF hφ).comp
      (Continuous.prodMk_left x).continuousOn fun _ ht => ⟨uIcc_subset_Icc ha hb ht, hx⟩
  refine intervalIntegral.integral_deriv_eq_sub (fun t ht => ?_) hc.intervalIntegrable
  exact (hasDerivAt_jacobianIntegrand (hF t (uIcc_subset_Icc ha hb ht) x hx)
    (hφ.differentiable (by simp) _)).differentiableAt

theorem jacobianIntegral_sub (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    jacobianIntegral k r F φ b - jacobianIntegral k r F φ a =
      ∫ t in a..b, ∫ x in realBox k r, deriv (fun s => jacobianIntegrand F φ s x) t := by
  have hi (t : ℝ) (ht : t ∈ Icc 0 1) :
      IntegrableOn (jacobianIntegrand F φ t) (realBox k r) := by
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    have hc := (contDiffAt_jacobianIntegrand (hF t ht x hx) hφ).continuousAt
    exact (hc.comp (f := fun y => (t, y)) (Continuous.prodMk_right t).continuousAt).continuousWithinAt
  unfold jacobianIntegral
  rw [← integral_sub (hi b hb) (hi a ha), intervalIntegral_integral_swap]
  · exact setIntegral_congr_fun measurableSet_Icc fun _ hx =>
      (intervalIntegral_deriv_jacobianIntegrand_eq_sub hF hφ ha hb hx).symm
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (integrableOn_deriv_jacobianIntegrand_cylinder hF hφ).mono_set
      (prod_mono_left (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)))

namespace CylinderCutoff

variable (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)

include hw hr

theorem jacobianIntegral_eq (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    jacobianIntegral k r F φ a = jacobianIntegral k r F φ b := by
  apply sub_eq_zero.mp
  rw [jacobianIntegral_sub hF hφ hb ha]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
    intervalIntegral.integral_zero
  exact fun _ ht => hw.integral_deriv_jacobianIntegrand hF hφ hr (uIcc_subset_Icc hb ha ht)

end CylinderCutoff

end TimeIntegration

theorem jacobianEndpointEquality (hr : 0 < r) : JacobianEndpointEquality k r :=
  fun _ _ hF hφ hw => hw.jacobianIntegral_eq hF hφ hr
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

variable {G : (Fin k → ℂ) → Fin k → ℂ}

variable {m : ℕ} {g : Fin m → (Fin k → ℂ) → ℂ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (ha : ∀ i, AnalyticAt ℂ (g i) 0) (h0 : ∀ i, g i 0 = 0)

include hm hmk ha h0

theorem frequently_nonneg :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, g i u = (t : ℂ) :=
  frequently_nonneg_of_jacobianEndpointEquality hm hmk ha h0 (fun _ => jacobianEndpointEquality)

end DelaunayDirect.SaturatedPrice.SimultaneousValue
