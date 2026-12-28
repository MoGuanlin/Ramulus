module

public import DelaunayDirect.WeakPrice.Repair.InputControl
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set MeasureTheory
open scoped Topology

variable {f : Reading} {p : ℝ}

theorem interior_Q : interior Q = Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1 := by
  simp only [Q, interior_prod_eq, interior_Icc]

theorem interior_Q_ae_eq : interior Q =ᵐ[volume] Q := by
  rw [interior_Q, Q]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)

theorem ae_mem_interior_Q : ∀ᵐ y ∂volume.restrict Q, y ∈ interior Q := by
  rw [← Measure.restrict_congr_set interior_Q_ae_eq]
  exact ae_restrict_mem isOpen_interior.measurableSet

theorem ae_differentiableAt_of_locallyLipschitzOn {s : Set Triple} {F : Triple → ℝ}
    (hs : IsOpen s) (hF : LocallyLipschitzOn s F) :
    ∀ᵐ y ∂volume.restrict s, DifferentiableAt ℝ F y := by
  have : (volume : Measure Triple).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    infer_instance
  choose K U hU hL using fun y (hy : y ∈ s) => hF hy
  have hcover (y : Triple) (hy : y ∈ s) : interior (U y hy) ∈ 𝓝 y := by
    apply isOpen_interior.mem_nhds
    rw [mem_interior_iff_mem_nhds, ← hs.nhdsWithin_eq hy]
    exact hU y hy
  obtain ⟨T, hT, hsub⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover'
    (fun y hy => interior (U y hy)) hcover
  refine ae_restrict_of_ae_restrict_of_subset hsub ((ae_restrict_biUnion_iff _ hT _).mpr ?_)
  intro y _
  rw [ae_restrict_iff' isOpen_interior.measurableSet]
  filter_upwards [(hL y y.property).ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hzU
  exact (hz (interior_subset hzU)).differentiableAt (mem_interior_iff_mem_nhds.mp hzU)

def onTriple (f : Reading) (y : Triple) : ℝ := f y.1 y.2.1 y.2.2

theorem Input.regular_interior (hf : Input f p) : LocallyLipschitzOn (interior Q) (onTriple f) := by
  rw [interior_Q]
  exact hf.regular.mono fun _ hy =>
    ⟨hy.1, Ioo_subset_Icc_self hy.2.1, Ioo_subset_Icc_self hy.2.2⟩

theorem Input.ae_differentiableAt (hf : Input f p) :
    ∀ᵐ y ∂volume.restrict Q, DifferentiableAt ℝ (onTriple f) y := by
  rw [← Measure.restrict_congr_set interior_Q_ae_eq]
  exact ae_differentiableAt_of_locallyLipschitzOn isOpen_interior hf.regular_interior

def fderivJet (f : Reading) (y : Triple) : Jet :=
  let L := fderiv ℝ (onTriple f) y
  ⟨onTriple f y, L (1, 0, 0), L (0, 1, 0), L (0, 0, 1)⟩

theorem hasJet_fderivJet {y : Triple} (h : DifferentiableAt ℝ (onTriple f) y) :
    HasJet f y.1 y.2.1 y.2.2 (fderivJet f y) := by
  obtain ⟨T, k, Z⟩ := y
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact h.hasFDerivAt.comp_hasDerivAt_of_eq T
      ((hasDerivAt_id' T).prodMk (hasDerivAt_const T (k, Z))) rfl
  · exact h.hasFDerivAt.comp_hasDerivAt_of_eq k ((hasDerivAt_const k T).prodMk
      ((hasDerivAt_id' k).prodMk (hasDerivAt_const k Z))) rfl
  · exact h.hasFDerivAt.comp_hasDerivAt_of_eq Z ((hasDerivAt_const Z T).prodMk
      ((hasDerivAt_const Z k).prodMk (hasDerivAt_id' Z))) rfl

theorem Input.ae_hasJet (hf : Input f p) :
    ∀ᵐ y ∂volume.restrict Q, HasJet f y.1 y.2.1 y.2.2 (jet f y.1 y.2.1 y.2.2) := by
  filter_upwards [hf.ae_differentiableAt] with y hy
  have h := hasJet_fderivJet hy
  rw [h.jet_eq]
  exact h

theorem HasJet.transverse_bounds {T k Z : ℝ} {J : Jet} (h : HasJet f T k Z J)
    (hf : Input f p) (ht : T ∈ Icc 0 1) (hk : k ∈ Ioo (-1) 1) (hz : Z ∈ Ioo 0 1) :
    J.d₂ ∈ Icc 0 1 ∧ |J.d₃| ≤ p := by
  constructor
  · apply isClosed_Icc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h.second).2
    filter_upwards [Ioc_mem_nhdsGT hk.2] with l hl
    have hsec := hf.label T ht Z (Ioo_subset_Icc_self hz) k (Ioo_subset_Icc_self hk)
      l ⟨hl.1.le, hl.2⟩
    rw [slope_def_field]
    exact ⟨div_nonneg hsec.1 (sub_nonneg.mpr hl.1.le), (div_le_one (sub_pos.mpr hl.1)).mpr hsec.2⟩
  · rw [← Real.norm_eq_abs]
    apply h.third.le_of_lip' (zero_le_one.trans hf.price.1)
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with y hy
    simpa only [Real.norm_eq_abs] using
      hf.position T ht k (Ioo_subset_Icc_self hk) y hy Z (Ioo_subset_Icc_self hz)

theorem Input.ae_transverse_bounds (hf : Input f p) :
    ∀ᵐ y ∂volume.restrict Q, (jet f y.1 y.2.1 y.2.2).d₂ ∈ Icc 0 1 ∧
      |(jet f y.1 y.2.1 y.2.2).d₃| ≤ p := by
  filter_upwards [ae_mem_interior_Q, hf.ae_hasJet] with y hy hj
  rw [interior_Q] at hy
  exact hj.transverse_bounds hf (Ioo_subset_Icc_self hy.1) hy.2.1 hy.2.2

theorem Input.aemeasurable (hf : Input f p) : AEMeasurable (onTriple f) (volume.restrict Q) := by
  rw [← Measure.restrict_congr_set interior_Q_ae_eq]
  exact hf.regular_interior.continuousOn.aemeasurable isOpen_interior.measurableSet

theorem Input.aemeasurable_partials (hf : Input f p) :
    AEMeasurable (fun y : Triple => (jet f y.1 y.2.1 y.2.2).d₁) (volume.restrict Q) ∧
    AEMeasurable (fun y : Triple => (jet f y.1 y.2.1 y.2.2).d₂) (volume.restrict Q) ∧
    AEMeasurable (fun y : Triple => (jet f y.1 y.2.1 y.2.2).d₃) (volume.restrict Q) := by
  have he : fderivJet f =ᵐ[volume.restrict Q] fun y => jet f y.1 y.2.1 y.2.2 :=
    hf.ae_differentiableAt.mono fun _ hy => (hasJet_fderivJet hy).jet_eq.symm
  exact ⟨(measurable_fderiv_apply_const ℝ (onTriple f) (1, 0, 0)).aemeasurable.congr
      (he.fun_comp Jet.d₁),
    (measurable_fderiv_apply_const ℝ (onTriple f) (0, 1, 0)).aemeasurable.congr
      (he.fun_comp Jet.d₂),
    (measurable_fderiv_apply_const ℝ (onTriple f) (0, 0, 1)).aemeasurable.congr
      (he.fun_comp Jet.d₃)⟩

theorem Input.aemeasurable_M (hf : Input f p) :
    AEMeasurable (fun y : Triple => M (jet f y.1 y.2.1 y.2.2)) (volume.restrict Q) :=
  hf.aemeasurable_partials.1.neg.max aemeasurable_const

theorem Input.aemeasurable_E (hf : Input f p) :
    AEMeasurable (fun y : Triple => E p y.1 y.2.1 y.2.2 (jet f y.1 y.2.1 y.2.2))
      (volume.restrict Q) := by
  obtain ⟨h₁, h₂, h₃⟩ := hf.aemeasurable_partials
  have h₀ : AEMeasurable (fun y : Triple => (jet f y.1 y.2.1 y.2.2).val) (volume.restrict Q) :=
    hf.aemeasurable
  have hℓ : Measurable ell := by unfold ell lambda; fun_prop
  have hc : Measurable cosPhi := by unfold cosPhi lambda; fun_prop
  have hB : AEMeasurable (fun y : Triple => Bf y.1 y.2.1 y.2.2 (jet f y.1 y.2.1 y.2.2))
      (volume.restrict Q) := by
    unfold Bf
    fun_prop
  unfold E cone
  fun_prop

theorem Input.aemeasurable_residual (hf : Input f p) :
    AEMeasurable (residual f p) (volume.restrict Q) :=
  hf.aemeasurable_E.add hf.aemeasurable_M

end DelaunayDirect.WeakPrice.Repair
