module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueJacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

def jacobianIntegral (k : ℕ) (r : ℝ)
    (F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ)
    (φ : (Fin (k + k) → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in realBox k r, jacobianIntegrand F φ t x

variable {k : ℕ} {r t : ℝ} {F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ}
    {φ : (Fin (k + k) → ℝ) → ℝ}

namespace CylinderCutoff

theorem jacobianIntegral_initial (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) :
    jacobianIntegral k r F φ 0 = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hx => hw.jacobianIntegrand_initial hx

end CylinderCutoff

theorem jacobianIntegral_pos_of_eventually_pos
    (hi : IntegrableOn (jacobianIntegrand F φ t) (realBox k r))
    (hn : ∀ x ∈ realBox k r, 0 ≤ jacobianIntegrand F φ t x)
    (hp : ∀ᶠ x in 𝓝 0, x ∈ realBox k r ∧ 0 < jacobianIntegrand F φ t x) :
    0 < jacobianIntegral k r F φ t := by
  have hae : 0 ≤ᵐ[volume.restrict (realBox k r)] jacobianIntegrand F φ t :=
    (ae_restrict_mem measurableSet_Icc).mono hn
  apply (setIntegral_pos_iff_support_of_nonneg_ae hae hi).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := 0)
  exact hp.mono fun _ hx => ⟨hx.2.ne', hx.1⟩

def JacobianEndpointEquality (k : ℕ) (r : ℝ) : Prop :=
  ∀ (F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ) (φ : (Fin (k + k) → ℝ) → ℝ),
    (∀ t ∈ Icc 0 1, ∀ x ∈ realBox k r, ContDiffAt ℝ ∞ (uncurry F) (t, x)) →
    ContDiff ℝ ∞ φ → CylinderCutoff (realBox k r) (φ ∘ uncurry F) →
    jacobianIntegral k r F φ 0 = jacobianIntegral k r F φ 1

variable {G : (Fin k → ℂ) → Fin k → ℂ} {y : Fin k → ℂ} {η : ℝ}

namespace IsolatingCube

variable (C : IsolatingCube G r)

include C

theorem exists_jacobianIntegral (hy : ‖y‖ < boundaryMin G r / 4) (hmiss : y ∉ G '' cube k r) :
    ∃ η : ℝ, 0 < η ∧ ∃ ε ∈ Ioo 0 (boundaryMin G r / 2),
      ∃ φ : (Fin (k + k) → ℝ) → ℝ, IsSmoothBump φ ε ∧
        CylinderCutoff (realBox k r) (φ ∘ uncurry (realPerturbation G y η)) ∧
        (∀ t, IntegrableOn (jacobianIntegrand (realPerturbation G y η) φ t) (realBox k r)) ∧
        jacobianIntegral k r (realPerturbation G y η) φ 0 = 0 ∧
        0 < jacobianIntegral k r (realPerturbation G y η) φ 1 := by
  obtain ⟨η, hη, ε, hε, φ, hφ, hw, _, hn, hp⟩ := C.exists_jacobianIntegrand hy hmiss
  have hi (t : ℝ) := (C.continuousOn_jacobianIntegrand hw t).integrableOn_Icc (μ := volume)
  exact ⟨η, hη, ε, hε, φ, hφ, hw, hi, hw.jacobianIntegral_initial,
    jacobianIntegral_pos_of_eventually_pos (hi 1) hn hp⟩

theorem cover_of_jacobianEndpointEquality (heq : JacobianEndpointEquality k r) :
    ball 0 (boundaryMin G r / 4) ⊆ G '' cube k r := by
  intro y hy
  by_contra hmiss
  obtain ⟨η, _, _, _, φ, hφ, hw, _, hi, hp⟩ :=
    C.exists_jacobianIntegral (mem_ball_zero_iff.mp hy) hmiss
  have he := heq (realPerturbation G y η) φ
    (fun t _ _ hx => C.contDiffAt_realPerturbation hx y η t) hφ.smooth hw
  exact hp.ne' (he.symm.trans hi)

end IsolatingCube

theorem hasLocalImage_of_jacobianEndpointEquality (hk : 1 ≤ k)
    (heq : ∀ r, 0 < r → JacobianEndpointEquality k r)
    (ha : AnalyticAt ℂ G 0) (h0 : G 0 = 0) (hi : ∀ᶠ u in 𝓝[≠] 0, G u ≠ 0) :
    HasLocalImage G :=
  hasLocalImage_of_cube_cover hk ha h0 hi fun r C =>
    C.cover_of_jacobianEndpointEquality (heq r C.pos)

theorem frequently_nonneg_of_jacobianEndpointEquality {m : ℕ}
    {g : Fin m → (Fin k → ℂ) → ℂ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (ha : ∀ i, AnalyticAt ℂ (g i) 0) (h0 : ∀ i, g i 0 = 0)
    (heq : ∀ r, 0 < r → JacobianEndpointEquality k r) :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, g i u = (t : ℂ) :=
  frequently_nonneg_of_local_image hm hmk ha h0
    (hasLocalImage_of_jacobianEndpointEquality (hm.trans hmk) heq)

end DelaunayDirect.SaturatedPrice.SimultaneousValue
