module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueCancellation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function Set Topology
open scoped ContDiff

section Divergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ι → ℝ} {φ : (ι → ℝ) → ℝ} {t : ℝ} {x : ι → ℝ}

def jacobianFlux (F : ℝ → (ι → ℝ) → ι → ℝ) (φ : (ι → ℝ) → ℝ) (j : ι)
    (t : ℝ) (x : ι → ℝ) : ℝ :=
  φ (F t x) * replacedDet F t x j

theorem hasFDerivAt_jacobianFlux (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) (j : ι) :
    HasFDerivAt (jacobianFlux F φ j t)
      (φ (F t x) • fderiv ℝ (fun y => replacedDet F t y j) x +
        replacedDet F t x j • fderiv ℝ (φ ∘ F t) x) x := by
  have hi := (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  have hf : DifferentiableAt ℝ (F t) x := (hF.differentiableAt (by simp)).comp x hi
  have hd : DifferentiableAt ℝ (fun y => replacedDet F t y j) x :=
    ((contDiffAt_replacedDet hF j).differentiableAt (by simp)).comp x hi
  exact (hφ.comp x hf).hasFDerivAt.mul hd.hasFDerivAt

theorem spatialPartial_jacobianFlux (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) (j : ι) :
    spatialPartial (jacobianFlux F φ j t) x j =
      φ (F t x) * spatialPartial (fun y => replacedDet F t y j) x j +
        replacedDet F t x j * spatialPartial (φ ∘ F t) x j :=
  DFunLike.congr_fun (hasFDerivAt_jacobianFlux hF hφ j).fderiv (Pi.single j 1)

theorem hasDerivAt_jacobianIntegrand (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) :
    HasDerivAt (fun s => jacobianIntegrand F φ s x)
      (∑ j, spatialPartial (jacobianFlux F φ j t) x j) t := by
  have hf := hF.differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (fun s => F s x) t :=
    hf.comp t (hasFDerivAt_prodMk_left t x).differentiableAt
  have hw : DifferentiableAt ℝ (fun s => φ (F s x)) t := hφ.comp t ht
  refine (hw.hasDerivAt.mul (hasDerivAt_det_spatial_fderiv_sum hF)).congr_deriv ?_
  simp_rw [spatialPartial_jacobianFlux hF hφ]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_replacedDet_mul_spatialPartial hf hφ,
    add_comm, mul_comm (deriv _ t)]

theorem hasDerivAt_jacobianFlux_update (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) (j : ι) :
    HasDerivAt (fun u => jacobianFlux F φ j t (update x j u))
      (spatialPartial (jacobianFlux F φ j t) x j) (x j) :=
  hasDerivAt_spatialPartial (hasFDerivAt_jacobianFlux hF hφ j).differentiableAt j

section Continuity

variable {p : ℝ × (ι → ℝ)}

theorem contDiffAt_jacobianIntegrand (hF : ContDiffAt ℝ ∞ (uncurry F) p)
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiffAt ℝ ∞ (uncurry (jacobianIntegrand F φ)) p :=
  (hφ.comp_contDiffAt p hF).mul (contDiffAt_det_spatial_fderiv hF)

theorem contDiffAt_jacobianFlux (hF : ContDiffAt ℝ ∞ (uncurry F) p)
    (hφ : ContDiff ℝ ∞ φ) (j : ι) :
    ContDiffAt ℝ ∞ (uncurry (jacobianFlux F φ j)) p :=
  (hφ.comp_contDiffAt p hF).mul (contDiffAt_replacedDet hF j)

variable {K : Set (ι → ℝ)}
    (hF : ∀ t ∈ Icc 0 1, ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : ContDiff ℝ ∞ φ)

include hF hφ

theorem continuousOn_deriv_jacobianIntegrand :
    ContinuousOn (fun q : ℝ × (ι → ℝ) => deriv (fun s => jacobianIntegrand F φ s q.2) q.1)
      (Icc 0 1 ×ˢ K) := by
  intro q hq
  have hi := contDiffAt_jacobianIntegrand (hF q.1 hq.1 q.2 hq.2) hφ
  exact (contDiffAt_deriv_time hi).continuousAt.continuousWithinAt

theorem continuousOn_spatialPartial_jacobianFlux (j : ι) :
    ContinuousOn (fun q : ℝ × (ι → ℝ) => spatialPartial (jacobianFlux F φ j q.1) q.2 j)
      (Icc 0 1 ×ˢ K) := by
  intro q hq
  have hj := contDiffAt_jacobianFlux (hF q.1 hq.1 q.2 hq.2) hφ j
  exact (hasFDerivAt_spatialColumn (hj.of_le (by simp)) j).continuousAt.continuousWithinAt

end Continuity

end Divergence

section Faces

variable {k : ℕ} {r t : ℝ} {x : Fin (k + k) → ℝ}
    {F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ} {φ : (Fin (k + k) → ℝ) → ℝ}

theorem CylinderCutoff.eventuallyEq_jacobianFlux_face
    (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)
    (ht : t ∈ Icc 0 1) (hx : x ∈ realBox k r) {i : Fin (k + k)}
    (hi : x i = -r ∨ x i = r) (j : Fin (k + k)) :
    uncurry (jacobianFlux F φ j) =ᶠ[𝓝 (t, x)] 0 := by
  filter_upwards [hw.face hr ht hx hi] with p hp
  change φ (F p.1 p.2) = 0 at hp
  rw [uncurry_apply_pair, jacobianFlux, hp, zero_mul, Pi.zero_apply]

theorem CylinderCutoff.jacobianFlux_face
    (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)
    (ht : t ∈ Icc 0 1) (hx : x ∈ realBox k r) {j : Fin (k + k)}
    (hj : x j = -r ∨ x j = r) : jacobianFlux F φ j t x = 0 :=
  (hw.eventuallyEq_jacobianFlux_face hr ht hx hj j).eq_of_nhds

theorem update_mem_realBox (hx : x ∈ realBox k r) (j : Fin (k + k)) {u : ℝ}
    (hu : u ∈ Icc (-r) r) : update x j u ∈ realBox k r :=
  ⟨le_update_iff.mpr ⟨hu.1, fun i _ => hx.1 i⟩, update_le_iff.mpr ⟨hu.2, fun i _ => hx.2 i⟩⟩

theorem hasDerivAt_jacobianFlux_line
    (hF : ∀ y ∈ realBox k r, ContDiffAt ℝ ∞ (uncurry F) (t, y)) (hφ : ContDiff ℝ ∞ φ)
    (hx : x ∈ realBox k r) (j : Fin (k + k)) {u : ℝ} (hu : u ∈ Icc (-r) r) :
    HasDerivAt (fun v => jacobianFlux F φ j t (update x j v))
      (spatialPartial (jacobianFlux F φ j t) (update x j u) j) u := by
  have hy := update_mem_realBox hx j hu
  simpa only [update_idem, update_self] using
    hasDerivAt_jacobianFlux_update (hF _ hy) (hφ.differentiable (by simp) _) j

theorem CylinderCutoff.jacobianFlux_endpoints
    (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)
    (ht : t ∈ Icc 0 1) (hx : x ∈ realBox k r) (j : Fin (k + k)) :
    jacobianFlux F φ j t (update x j (-r)) = 0 ∧ jacobianFlux F φ j t (update x j r) = 0 := by
  have h := neg_le_self hr.le
  exact ⟨hw.jacobianFlux_face hr ht (update_mem_realBox hx j (left_mem_Icc.mpr h))
      (.inl (update_self ..)),
    hw.jacobianFlux_face hr ht (update_mem_realBox hx j (right_mem_Icc.mpr h))
      (.inr (update_self ..))⟩

end Faces

end DelaunayDirect.SaturatedPrice.SimultaneousValue
