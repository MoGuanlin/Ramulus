module

public import DelaunayDirect.WeakPrice.Repair.AveragingMeans
import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set MeasureTheory
open scoped Topology

variable {f : Reading} {p : ℝ} {X : Triple}

theorem Input.integrableOn_fderiv_extendedP (hf : Input f p) (l : Level) :
    IntegrableOn (fderiv ℝ (onTriple (extendedP f))) l.extendedBox := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_extendedP l
  have hc : IntegrableOn (fun _ => (K : ℝ)) l.extendedBox :=
    integrableOn_const l.isCompact_extendedBox.measure_lt_top.ne
  refine hc.mono' (measurable_fderiv ℝ _).aestronglyMeasurable ?_
  have he : interior l.extendedBox =ᵐ[volume] l.extendedBox := by
    simp only [Level.extendedBox, interior_prod_eq, interior_Icc]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
  rw [← Measure.restrict_congr_set he]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with y hy
  exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy) hK

theorem Input.ae_fderivJet_extendedP_eq (hf : Input f p) (l : Level) :
    fderivJet (extendedP f) =ᵐ[volume.restrict l.extendedBox] jetAt (extendedP f) :=
  (hf.ae_differentiableAt_extendedP l).mono fun _ hy => (hasJet_fderivJet hy).jet_eq.symm

theorem Input.integrableOn_extended_partials (hf : Input f p) (l : Level) :
    IntegrableOn (fun y => (jetAt (extendedP f) y).d₁) l.extendedBox ∧
    IntegrableOn (fun y => (jetAt (extendedP f) y).d₂) l.extendedBox ∧
    IntegrableOn (fun y => (jetAt (extendedP f) y).d₃) l.extendedBox := by
  have hi (v : Triple) :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hf.integrableOn_fderiv_extendedP l)
  have he := hf.ae_fderivJet_extendedP_eq l
  exact ⟨(hi (1, 0, 0)).congr (he.fun_comp Jet.d₁), (hi (0, 1, 0)).congr (he.fun_comp Jet.d₂),
    (hi (0, 0, 1)).congr (he.fun_comp Jet.d₃)⟩

theorem Input.integrableOn_averagingCube_partials (hf : Input f p) (l : Level)
    (hX : X ∈ l.programBox) :
    IntegrableOn (fun y => (jetAt (extendedP f) y).d₁) (l.averagingCube X) ∧
    IntegrableOn (fun y => (jetAt (extendedP f) y).d₂) (l.averagingCube X) ∧
    IntegrableOn (fun y => (jetAt (extendedP f) y).d₃) (l.averagingCube X) := by
  obtain ⟨h₁, h₂, h₃⟩ := hf.integrableOn_extended_partials l
  have h := l.averagingCube_subset_extendedBox hX
  exact ⟨h₁.mono_set h, h₂.mono_set h, h₃.mono_set h⟩

namespace Level

def linearΦ (l : Level) : Triple →L[ℝ] Triple :=
  let D := (1 - l.α) • ContinuousLinearMap.id ℝ ℝ
  D.prodMap (D.prodMap (ContinuousLinearMap.id ℝ ℝ))

theorem linearΦ_apply (l : Level) (v : Triple) :
    l.linearΦ v = ((1 - l.α) * v.1, (1 - l.α) * v.2.1, v.2.2) := rfl

theorem hasFDerivAt_Φ (l : Level) (X : Triple) : HasFDerivAt l.Φ l.linearΦ X := by
  have h : l.Φ = fun Y => l.linearΦ Y + (l.α, 0, 0) := by
    funext Y
    simp only [Φ, linearΦ_apply, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
    ring
  rw [h]
  exact l.linearΦ.hasFDerivAt.add_const _

def cubeMeanJet (l : Level) (g : Reading) (X : Triple) : Jet :=
  ⟨l.cubeMean (onTriple g) X, l.cubeMean (fun y => (jetAt g y).d₁) X,
    l.cubeMean (fun y => (jetAt g y).d₂) X, l.cubeMean (fun y => (jetAt g y).d₃) X⟩

def contractJet (l : Level) (J : Jet) : Jet :=
  ⟨J.val, (1 - l.α) * J.d₁, (1 - l.α) * J.d₂, J.d₃⟩

def cubeMeanFDeriv (l : Level) (g : Reading) (X : Triple) : Triple →L[ℝ] ℝ :=
  ⨍ y in l.averagingCube X, fderiv ℝ (onTriple g) y

theorem cubeMeanFDeriv_apply (l : Level) {g : Reading}
    (hi : IntegrableOn (fderiv ℝ (onTriple g)) (l.averagingCube X)) (v : Triple) :
    l.cubeMeanFDeriv g X v = l.cubeMean (fun y => fderiv ℝ (onTriple g) y v) X := by
  rw [cubeMeanFDeriv, cubeMean, setAverage_eq, setAverage_eq,
    ← ContinuousLinearMap.integral_apply hi]
  rfl

end Level

private theorem Input.hasFDerivAt_integral_translate (hf : Input f p) (l : Level)
    {S : Set Triple} (hS : IsCompact S) (hs : S ⊆ interior l.extendedBox) :
    HasFDerivAt (fun v : Triple => ∫ y in S, onTriple (extendedP f) (v + y))
      (∫ y in S, fderiv ℝ (onTriple (extendedP f)) y) 0 := by
  have hb : ∀ᶠ v : Triple in 𝓝 0, ∀ y ∈ S, v + y ∈ l.extendedBox := by
    apply hS.eventually_forall_of_forall_eventually
    intro y hy
    exact continuous_add.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (by simpa using hs hy))
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_extendedP l
  have hsub := hs.trans interior_subset
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume.restrict S) (bound := fun _ => (K : ℝ))
    (F := fun v y => onTriple (extendedP f) (v + y))
    (F' := fderiv ℝ (onTriple (extendedP f))) hb ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hb] with v hv
    exact (hK.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun y hy => hv y hy)).aestronglyMeasurable hS.measurableSet
  · simpa only [zero_add, IntegrableOn] using (hf.integrableOn_extendedP l).mono_set hsub
  · exact ((hf.integrableOn_fderiv_extendedP l).mono_set hsub).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
    rw [Real.nnabs_coe]
    refine LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_
    simpa only [dist_add_right] using hK.dist_le_mul _ (hv y hy) _ (hw y hy)
  · exact integrableOn_const hS.measure_lt_top.ne
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (hf.ae_differentiableAt_extendedP l)] with y hy
    rw [hasFDerivAt_comp_add_right, zero_add]
    exact hy.hasFDerivAt

theorem Input.hasFDerivAt_meanP_of_subset (hf : Input f p) (l : Level)
    (hX : l.averagingCube X ⊆ interior l.extendedBox) :
    HasFDerivAt (onTriple (l.meanP f)) ((l.cubeMeanFDeriv (extendedP f) X).comp l.linearΦ) X := by
  have h := (hf.hasFDerivAt_integral_translate l (l.isCompact_averagingCube X) hX).const_smul
    (volume.real (l.averagingCube X))⁻¹
  rw [← sub_self (l.Φ X)] at h
  have hd := h.comp X ((l.hasFDerivAt_Φ X).sub_const (l.Φ X))
  rw [Level.cubeMeanFDeriv, setAverage_eq]
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
  change l.cubeMean (onTriple (extendedP f)) Y = _
  rw [l.cubeMean_translate _ X Y, Level.cubeMean, setAverage_eq]
  rfl

theorem Input.cubeMeanJet_extendedP_eq (hf : Input f p) (l : Level)
    (hX : l.averagingCube X ⊆ l.extendedBox) :
    l.cubeMeanJet (extendedP f) X =
      let L := l.cubeMeanFDeriv (extendedP f) X
      ⟨onTriple (l.meanP f) X, L (1, 0, 0), L (0, 1, 0), L (0, 0, 1)⟩ := by
  have hi := (hf.integrableOn_fderiv_extendedP l).mono_set hX
  have he : jetAt (extendedP f) =ᵐ[volume.restrict (l.averagingCube X)] fderivJet (extendedP f) :=
    ae_restrict_of_ae_restrict_of_subset hX (hf.ae_fderivJet_extendedP_eq l).symm
  simp only [Level.cubeMeanJet, l.cubeMeanFDeriv_apply hi, Jet.mk.injEq]
  exact ⟨rfl, average_congr (he.fun_comp Jet.d₁), average_congr (he.fun_comp Jet.d₂),
    average_congr (he.fun_comp Jet.d₃)⟩

theorem Input.hasJet_meanP_of_subset (hf : Input f p) (l : Level)
    (hX : l.averagingCube X ⊆ interior l.extendedBox) :
    HasJet (l.meanP f) X.1 X.2.1 X.2.2 (l.contractJet (l.cubeMeanJet (extendedP f) X)) := by
  have h := hf.hasFDerivAt_meanP_of_subset l hX
  have hj := hasJet_fderivJet (f := l.meanP f) h.differentiableAt
  rw [fderivJet, h.fderiv] at hj
  rw [hf.cubeMeanJet_extendedP_eq l (hX.trans interior_subset)]
  have hw : l.linearΦ (1, 0, 0) = (1 - l.α) • ((1, 0, 0) : Triple) := by
    simp [Level.linearΦ_apply]
  have hk : l.linearΦ (0, 1, 0) = (1 - l.α) • ((0, 1, 0) : Triple) := by
    simp [Level.linearΦ_apply]
  have hu : l.linearΦ (0, 0, 1) = (0, 0, 1) := by simp [Level.linearΦ_apply]
  simpa only [Level.contractJet, ContinuousLinearMap.comp_apply, hw, hk, hu, map_smul,
    smul_eq_mul] using hj

theorem Input.eventually_hasJet_meanP (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    ∀ᶠ Y in 𝓝 X, HasJet (l.meanP f) Y.1 Y.2.1 Y.2.2
      (l.contractJet (l.cubeMeanJet (extendedP f) Y)) :=
  (l.eventually_averagingCube_subset_interior hX).mono fun _ hY => hf.hasJet_meanP_of_subset l hY

theorem Input.hasJet_meanP (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    HasJet (l.meanP f) X.1 X.2.1 X.2.2 (l.contractJet (l.cubeMeanJet (extendedP f) X)) :=
  (hf.eventually_hasJet_meanP l hX).self_of_nhds

theorem Input.jetAt_meanP (hf : Input f p) (l : Level) (hX : X ∈ l.programBox) :
    jetAt (l.meanP f) X = l.contractJet (l.cubeMeanJet (extendedP f) X) :=
  (hf.hasJet_meanP l hX).jet_eq

end DelaunayDirect.WeakPrice.Repair
