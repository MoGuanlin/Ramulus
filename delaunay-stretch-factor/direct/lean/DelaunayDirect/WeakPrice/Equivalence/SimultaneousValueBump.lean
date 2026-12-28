module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValuePerturbation
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function Metric Set Topology
open scoped ContDiff

variable {k : ℕ} {r ε η t : ℝ} {G : (Fin k → ℂ) → Fin k → ℂ} {y : Fin k → ℂ}

structure IsSmoothBump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  bounds : ∀ z, ψ z ∈ Icc 0 1
  one : ψ =ᶠ[𝓝 0] 1
  support : tsupport ψ ⊆ ball 0 ε

theorem exists_smooth_bump (k : ℕ) (hε : 0 < ε) :
    ∃ ψ : (Fin k → ℂ) → ℝ, IsSmoothBump ψ ε := by
  let ψ : ContDiffBump (0 : Fin k → ℂ) :=
    ⟨ε / 2 / 2, ε / 2, half_pos (half_pos hε), half_lt_self (half_pos hε)⟩
  refine ⟨ψ, ψ.contDiff, fun _ => ⟨ψ.nonneg, ψ.le_one⟩, ψ.eventuallyEq_one, ?_⟩
  rw [ψ.tsupport_eq]
  exact closedBall_subset_ball (half_lt_self hε)

section Cylinder

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

structure CylinderCutoff (K : Set E) (w : ℝ × E → ℝ) : Prop where
  bounds : ∀ p, w p ∈ Icc 0 1
  smooth : ∀ t, ∀ u ∈ K, ContDiffAt ℝ ∞ w (t, u)
  initial : ∀ u ∈ K, w =ᶠ[𝓝 (0, u)] 0
  lateral : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier K, w =ᶠ[𝓝 (t, u)] 0
  final : w =ᶠ[𝓝 (1, 0)] 1

theorem IsSmoothBump.cylinderCutoff {ψ : V → ℝ} (h : IsSmoothBump ψ ε)
    {K : Set E} (hK : IsClosed K) (h0 : 0 ∈ K) {F : ℝ × E → V}
    (hs : ∀ t, ∀ u ∈ K, ContDiffAt ℝ ∞ F (t, u))
    (hi : ∀ u ∈ K, ε ≤ ‖F (0, u)‖)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier K, ε ≤ ‖F (t, u)‖)
    (hf : F (1, 0) = 0) : CylinderCutoff K (ψ ∘ F) := by
  have hzero (t : ℝ) (u : E) (hu : u ∈ K) (hle : ε ≤ ‖F (t, u)‖) :
      ψ ∘ F =ᶠ[𝓝 (t, u)] 0 := by
    have hn : F (t, u) ∉ tsupport ψ :=
      fun hm => hle.not_gt (mem_ball_zero_iff.mp (h.support hm))
    exact (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto (hs t u hu).continuousAt
  refine ⟨fun _ => h.bounds _, fun t u hu => h.smooth.comp_contDiffAt _ (hs t u hu),
    fun u hu => hzero 0 u hu (hi u hu),
    fun t ht u hu => hzero t u (hK.frontier_subset hu) (hl t ht u hu), ?_⟩
  have ht := (hs 1 0 h0).continuousAt.tendsto
  rw [hf] at ht
  exact h.one.comp_tendsto ht

namespace CylinderCutoff

variable {K : Set E} {w : ℝ × E → ℝ}

theorem pullback (h : CylinderCutoff K w) (e : V ≃L[ℝ] E) :
    CylinderCutoff (e ⁻¹' K) (w ∘ Prod.map id e) := by
  have he : ContDiff ℝ ∞ (Prod.map (id : ℝ → ℝ) e) :=
    contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  refine ⟨fun _ => h.bounds _, fun t x hx =>
    (h.smooth t (e x) hx).comp (f := Prod.map id e) (t, x) he.contDiffAt,
    fun x hx => (h.initial (e x) hx).comp_tendsto he.continuous.continuousAt, ?_, ?_⟩
  · intro t ht x hx
    have hf : e x ∈ frontier K := e.continuous.frontier_preimage_subset K hx
    exact (h.lateral t ht (e x) hf).comp_tendsto he.continuous.continuousAt
  · have ht : Tendsto (Prod.map (id : ℝ → ℝ) e) (𝓝 (1, 0)) (𝓝 (1, 0)) := by
      simpa only [Prod.map_apply, id_eq, map_zero] using he.continuous.tendsto (1, 0)
    exact h.final.comp_tendsto ht

end CylinderCutoff

end Cylinder

namespace IsolatingCube

variable (C : IsolatingCube G r)

include C

theorem exists_cutoff (hy : ‖y‖ < boundaryMin G r / 4) (hmiss : y ∉ G '' cube k r) :
    ∃ η : ℝ, 0 < η ∧ (fderiv ℂ (perturbation G y η 1) 0).IsInvertible ∧
      (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0 ∧
      ∃ ε ∈ Ioo 0 (boundaryMin G r / 2), (∀ u ∈ cube k r, ε < ‖G u - y‖) ∧
        ∃ ψ : (Fin k → ℂ) → ℝ, IsSmoothBump ψ ε ∧
          CylinderCutoff (cube k r) (ψ ∘ uncurry (perturbation G y η)) := by
  obtain ⟨η, hη, _, h⟩ := C.exists_perturbation
  obtain ⟨hi, hd, hb⟩ := h y hy
  obtain ⟨ε, hε, hsmall, h₀⟩ := C.exists_radius_of_notMem hmiss
  obtain ⟨ψ, hψ⟩ := exists_smooth_bump k hε
  refine ⟨η, hη, hi, hd, ε, ⟨hε, hsmall⟩, h₀, ψ, hψ, ?_⟩
  refine hψ.cylinderCutoff (isCompact_cube k r).isClosed C.zero_mem
    (fun t _ hu => C.contDiffAt_perturbation hu y η t) ?_
    (fun t ht u hu => (hsmall.trans (hb t ht u hu)).le) (C.perturbation_one_zero y η)
  intro u hu
  rw [uncurry_apply_pair, perturbation_zero]
  exact (h₀ u hu).le

end IsolatingCube

def realBox (k : ℕ) (r : ℝ) : Set (Fin (k + k) → ℝ) :=
  Icc (fun _ => -r) (fun _ => r)

theorem realBox_eq_preimage (k : ℕ) (hr : 0 ≤ r) :
    realBox k r = (realCoords k).symm ⁻¹' cube k r :=
  (image_cube k hr).symm.trans ((realCoords k).toHomeomorph.image_eq_preimage_symm _)

variable {x : Fin (k + k) → ℝ} {ψ : (Fin k → ℂ) → ℝ}

theorem norm_realCoords_le (u : Fin k → ℂ) : ‖realCoords k u‖ ≤ ‖u‖ := by
  have hu : u ∈ cube k ‖u‖ := (mem_cube_iff (norm_nonneg u)).mpr fun i =>
    ⟨(Complex.abs_re_le_norm _).trans (norm_le_pi_norm u i),
      (Complex.abs_im_le_norm _).trans (norm_le_pi_norm u i)⟩
  exact mem_closedBall_zero_iff.mp hu

theorem IsSmoothBump.real (h : IsSmoothBump ψ ε) :
    IsSmoothBump (ψ ∘ (realCoords k).symm) ε := by
  refine ⟨h.smooth.comp (realCoords k).symm.contDiff, fun _ => h.bounds _, ?_, ?_⟩
  · have ht := (realCoords k).symm.continuous.tendsto 0
    rw [map_zero] at ht
    exact h.one.comp_tendsto ht
  · intro x hx
    have hm := tsupport_comp_subset_preimage ψ (realCoords k).symm.continuous hx
    have hle := norm_realCoords_le ((realCoords k).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hle
    exact mem_ball_zero_iff.mpr (hle.trans_lt (mem_ball_zero_iff.mp (h.support hm)))

theorem mem_frontier_realBox_iff (hr : 0 < r) :
    x ∈ frontier (realBox k r) ↔ x ∈ realBox k r ∧ ∃ j, x j = -r ∨ x j = r := by
  rw [realBox_eq_preimage k hr.le,
    ← (realCoords k).symm.isOpenMap.preimage_frontier_eq_frontier_preimage
      (realCoords k).symm.continuous]
  change (realCoords k).symm x ∈ frontier (cube k r) ↔ _
  rw [mem_frontier_cube_iff hr, ContinuousLinearEquiv.apply_symm_apply]
  rfl

def realPerturbation (G : (Fin k → ℂ) → Fin k → ℂ) (y : Fin k → ℂ) (η t : ℝ) :
    (Fin (k + k) → ℝ) → Fin (k + k) → ℝ :=
  realCoords k ∘ perturbation G y η t ∘ (realCoords k).symm

theorem IsolatingCube.contDiffAt_realPerturbation (C : IsolatingCube G r)
    (hx : x ∈ realBox k r) (y : Fin k → ℂ) (η t : ℝ) :
    ContDiffAt ℝ ∞ (uncurry (realPerturbation G y η)) (t, x) := by
  rw [realBox_eq_preimage k C.pos.le] at hx
  have he : ContDiff ℝ ∞ (Prod.map (id : ℝ → ℝ) (realCoords k).symm) :=
    contDiff_fst.prodMk ((realCoords k).symm.contDiff.comp contDiff_snd)
  exact (realCoords k).contDiff.comp_contDiffAt _
    ((C.contDiffAt_perturbation hx y η t).comp
      (f := Prod.map id (realCoords k).symm) (t, x) he.contDiffAt)

theorem CylinderCutoff.real (h : CylinderCutoff (cube k r) (ψ ∘ uncurry (perturbation G y η)))
    (hr : 0 ≤ r) :
    CylinderCutoff (realBox k r)
      ((ψ ∘ (realCoords k).symm) ∘ uncurry (realPerturbation G y η)) := by
  have he : (ψ ∘ (realCoords k).symm) ∘ uncurry (realPerturbation G y η) =
      (ψ ∘ uncurry (perturbation G y η)) ∘ Prod.map id (realCoords k).symm := by
    funext p
    exact congrArg ψ ((realCoords k).symm_apply_apply (perturbation G y η p.1
      ((realCoords k).symm p.2)))
  rw [he, realBox_eq_preimage k hr]
  exact h.pullback _

theorem CylinderCutoff.face {w : ℝ × (Fin (k + k) → ℝ) → ℝ}
    (h : CylinderCutoff (realBox k r) w) (hr : 0 < r) (ht : t ∈ Icc 0 1)
    (hx : x ∈ realBox k r) {j : Fin (k + k)} (hj : x j = -r ∨ x j = r) :
    w =ᶠ[𝓝 (t, x)] 0 :=
  h.lateral t ht x ((mem_frontier_realBox_iff hr).mpr ⟨hx, j, hj⟩)

theorem IsolatingCube.exists_real_cutoff (C : IsolatingCube G r)
    (hy : ‖y‖ < boundaryMin G r / 4) (hmiss : y ∉ G '' cube k r) :
    ∃ η : ℝ, 0 < η ∧ (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0 ∧
      ∃ ε ∈ Ioo 0 (boundaryMin G r / 2), ∃ φ : (Fin (k + k) → ℝ) → ℝ,
        IsSmoothBump φ ε ∧ CylinderCutoff (realBox k r) (φ ∘ uncurry (realPerturbation G y η)) := by
  obtain ⟨η, hη, _, hd, ε, hε, _, ψ, hψ, hw⟩ := C.exists_cutoff hy hmiss
  exact ⟨η, hη, hd, ε, hε, ψ ∘ (realCoords k).symm, hψ.real, hw.real C.pos.le⟩

end DelaunayDirect.SaturatedPrice.SimultaneousValue
