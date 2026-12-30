module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueBump
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function Metric Set Topology
open scoped ContDiff

section RealCoordinates

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasFDerivAt_real_conj (e : E ≃L[ℝ] V) {f : E → E} {A : E →L[ℂ] E} {x : V}
    (h : HasFDerivAt f A (e.symm x)) :
    HasFDerivAt (e ∘ f ∘ e.symm) (e.conjContinuousAlgEquiv (A.restrictScalars ℝ)) x :=
  e.hasFDerivAt.comp x ((h.restrictScalars ℝ).comp x e.symm.hasFDerivAt)

theorem det_real_conj (e : E ≃L[ℝ] V) (A : E →L[ℂ] E) :
    (e.conjContinuousAlgEquiv (A.restrictScalars ℝ)).det = ‖A.det‖ ^ 2 := by
  refine (LinearMap.det_conj (A.toLinearMap.restrictScalars ℝ) e.toLinearEquiv).trans ?_
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

end RealCoordinates

section Integrand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {φ : E → ℝ} {F : ℝ → E → E} {t : ℝ} {x : E}

def jacobianIntegrand (F : ℝ → E → E) (φ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  φ (F t x) * (fderiv ℝ (F t) x).det

theorem contDiffAt_spatial_fderiv {p : ℝ × E} (h : ContDiffAt ℝ ∞ (uncurry F) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => fderiv ℝ (F q.1) q.2) p := by
  refine ContDiffAt.fderiv (n := ∞) (f := fun q : ℝ × E => F q.1) (g := Prod.snd)
    ?_ contDiffAt_snd (by simp)
  exact h.comp (p, p.2) (f := fun q : (ℝ × E) × E => (q.1.1, q.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem CylinderCutoff.continuousAt_jacobianIntegrand (h : CylinderCutoff K (φ ∘ uncurry F))
    (hx : x ∈ K) (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) :
    ContinuousAt (uncurry (jacobianIntegrand F φ)) (t, x) :=
  (h.smooth t x hx).continuousAt.mul
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (contDiffAt_spatial_fderiv hF).continuousAt)

theorem CylinderCutoff.jacobianIntegrand_initial (h : CylinderCutoff K (φ ∘ uncurry F)) :
    EqOn (jacobianIntegrand F φ 0) 0 K := by
  intro x hx
  have he : φ (F 0 x) = 0 := (h.initial x hx).eq_of_nhds
  rw [jacobianIntegrand, he, zero_mul, Pi.zero_apply]

theorem CylinderCutoff.jacobianIntegrand_final (h : CylinderCutoff K (φ ∘ uncurry F)) :
    uncurry (jacobianIntegrand F φ) =ᶠ[𝓝 (1, 0)]
      fun p : ℝ × E => (fderiv ℝ (F p.1) p.2).det := by
  filter_upwards [h.final] with p hp
  change φ (F p.1 p.2) = 1 at hp
  rw [uncurry_apply_pair, jacobianIntegrand, hp, one_mul]

end Integrand

variable {k : ℕ} {r η : ℝ} {G : (Fin k → ℂ) → Fin k → ℂ} {y : Fin k → ℂ}
    {x : Fin (k + k) → ℝ} {φ : (Fin (k + k) → ℝ) → ℝ}

theorem realBox_mem_nhds (k : ℕ) (hr : 0 < r) : realBox k r ∈ 𝓝 0 := by
  rw [realBox_eq_preimage k hr.le]
  apply (realCoords k).symm.continuous.continuousAt.preimage_mem_nhds
  rw [map_zero]
  exact cube_mem_nhds k hr

namespace IsolatingCube

variable (C : IsolatingCube G r)

include C

theorem hasFDerivAt_realPerturbation (hx : x ∈ realBox k r) (y : Fin k → ℂ) (η t : ℝ) :
    HasFDerivAt (realPerturbation G y η t)
      ((realCoords k).conjContinuousAlgEquiv
        ((fderiv ℂ (perturbation G y η t) ((realCoords k).symm x)).restrictScalars ℝ)) x := by
  rw [realBox_eq_preimage k C.pos.le] at hx
  exact hasFDerivAt_real_conj (realCoords k)
    (C.analyticOnNhd_perturbation y η t _ hx).differentiableAt.hasFDerivAt

theorem det_fderiv_realPerturbation (hx : x ∈ realBox k r) (y : Fin k → ℂ) (η t : ℝ) :
    (fderiv ℝ (realPerturbation G y η t) x).det =
      ‖(fderiv ℂ (perturbation G y η t) ((realCoords k).symm x)).det‖ ^ 2 := by
  rw [(C.hasFDerivAt_realPerturbation hx y η t).fderiv, det_real_conj]

theorem det_fderiv_realPerturbation_nonneg (hx : x ∈ realBox k r) (y : Fin k → ℂ) (η t : ℝ) :
    0 ≤ (fderiv ℝ (realPerturbation G y η t) x).det := by
  rw [C.det_fderiv_realPerturbation hx]
  exact sq_nonneg _

variable (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry (realPerturbation G y η)))

include hw

theorem continuousOn_jacobianIntegrand (t : ℝ) :
    ContinuousOn (jacobianIntegrand (realPerturbation G y η) φ t) (realBox k r) := by
  intro x hx
  have hc := hw.continuousAt_jacobianIntegrand hx (C.contDiffAt_realPerturbation hx y η t)
  exact (hc.comp (f := fun u => (t, u)) (Continuous.prodMk_right t).continuousAt).continuousWithinAt

theorem jacobianIntegrand_nonneg (t : ℝ) (hx : x ∈ realBox k r) :
    0 ≤ jacobianIntegrand (realPerturbation G y η) φ t x :=
  mul_nonneg (hw.bounds (t, x)).1 (C.det_fderiv_realPerturbation_nonneg hx y η t)

theorem jacobianIntegrand_one_zero :
    jacobianIntegrand (realPerturbation G y η) φ 1 0 =
      ‖(fderiv ℂ (perturbation G y η 1) 0).det‖ ^ 2 := by
  have h0 := mem_of_mem_nhds (realBox_mem_nhds k C.pos)
  refine hw.jacobianIntegrand_final.eq_of_nhds.trans ?_
  rw [C.det_fderiv_realPerturbation h0, _root_.map_zero]

theorem eventually_jacobianIntegrand_pos (hd : (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0) :
    ∀ᶠ p : ℝ × (Fin (k + k) → ℝ) in 𝓝 (1, 0),
      0 < jacobianIntegrand (realPerturbation G y η) φ p.1 p.2 := by
  have h0 := mem_of_mem_nhds (realBox_mem_nhds k C.pos)
  have hc := hw.continuousAt_jacobianIntegrand h0 (C.contDiffAt_realPerturbation h0 y η 1)
  apply hc.tendsto.eventually_const_lt
  rw [uncurry_apply_pair, C.jacobianIntegrand_one_zero hw, sq_pos_iff, norm_ne_zero_iff]
  exact hd

omit hw in
theorem exists_jacobianIntegrand (hy : ‖y‖ < boundaryMin G r / 4) (hmiss : y ∉ G '' cube k r) :
    ∃ η : ℝ, 0 < η ∧ ∃ ε ∈ Ioo 0 (boundaryMin G r / 2),
      ∃ φ : (Fin (k + k) → ℝ) → ℝ, IsSmoothBump φ ε ∧
        CylinderCutoff (realBox k r) (φ ∘ uncurry (realPerturbation G y η)) ∧
        EqOn (jacobianIntegrand (realPerturbation G y η) φ 0) 0 (realBox k r) ∧
        (∀ x ∈ realBox k r, 0 ≤ jacobianIntegrand (realPerturbation G y η) φ 1 x) ∧
        ∀ᶠ x in 𝓝 0, x ∈ realBox k r ∧ 0 < jacobianIntegrand (realPerturbation G y η) φ 1 x := by
  obtain ⟨η, hη, hd, ε, hε, φ, hφ, hw⟩ := C.exists_real_cutoff hy hmiss
  refine ⟨η, hη, ε, hε, φ, hφ, hw, hw.jacobianIntegrand_initial,
    fun _ hx => C.jacobianIntegrand_nonneg hw 1 hx, ?_⟩
  exact (eventually_mem_set.mpr (realBox_mem_nhds k C.pos)).and
    (((Continuous.prodMk_right (1 : ℝ)).tendsto 0).eventually
      (C.eventually_jacobianIntegrand_pos hw hd))

end IsolatingCube

end DelaunayDirect.SaturatedPrice.SimultaneousValue
