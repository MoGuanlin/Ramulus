module

public import DelaunayDirect.UpperDirect.TerminalReadingSupport
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Set Metric MeasureTheory Filter
open scoped NNReal Topology

theorem exists_lipschitz_extension_cthickening {E : Type*} [MetricSpace E] [ProperSpace E]
    {K U : Set E} {u : E → ℝ} (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U)
    (hu : LocallyLipschitzOn U u) :
    ∃ δ > 0, cthickening δ K ⊆ U ∧
      ∃ L G, LipschitzWith L G ∧ EqOn G u (cthickening δ K) := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_cthickening_subset_open hU hsub
  obtain ⟨L, hL⟩ := (hu.mono hs).exists_lipschitzOnWith_of_compact hK.cthickening
  obtain ⟨G, hG, he⟩ := hL.extend_real
  exact ⟨δ, hδ, hs, L, G, hG, he.symm⟩

structure ReadingExtensionOn (f g : ℝ → ℝ → ℝ → ℝ) (K : Set (ℝ × ℝ × ℝ))
    (δ : ℝ) (L : ℝ≥0) : Prop where
  pos : 0 < δ
  inside : cthickening δ K ⊆ readingOpenBox
  lipschitz : LipschitzWith L (readingMap g)
  eqOn : EqOn (readingMap g) (readingMap f) (cthickening δ K)

variable {f g : ℝ → ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {δ P ε : ℝ} {L : ℝ≥0}
  {a : ℝ × ℝ × ℝ}

theorem ReadingLocallyLipschitz.exists_extension (hf : ReadingLocallyLipschitz f)
    (hK : IsCompact K) (hsub : K ⊆ readingOpenBox) :
    ∃ δ L g, ReadingExtensionOn f g K δ L := by
  have ho : LocallyLipschitzOn readingOpenBox (readingMap f) :=
    LocallyLipschitzOn.mono hf (prod_mono_right (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  obtain ⟨δ, hδ, hs, L, G, hG, he⟩ :=
    exists_lipschitz_extension_cthickening hK isOpen_readingOpenBox hsub ho
  exact ⟨δ, L, fun t k z => G (t, k, z), hδ, hs, hG, he⟩

theorem isAddHaarMeasure_readingVolume :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
  infer_instance

attribute [local instance] isAddHaarMeasure_readingVolume

namespace ReadingExtensionOn

variable (hg : ReadingExtensionOn f g K δ L)
include hg

theorem thickening_subset : thickening δ K ⊆ readingOpenBox :=
  (thickening_subset_cthickening δ K).trans hg.inside

theorem eventuallyEq (ha : a ∈ thickening δ K) : readingMap g =ᶠ[𝓝 a] readingMap f :=
  hg.eqOn.eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp (thickening_subset_interior_cthickening δ K ha))

theorem derivs_eq (ha : a ∈ thickening δ K) :
    readingDerivT g a = readingDerivT f a ∧ readingDerivK g a = readingDerivK f a ∧
      readingDerivZ g a = readingDerivZ f a := by
  have he := hg.eventuallyEq ha
  have ht : Continuous (fun t : ℝ => (t, a.2)) := Continuous.prodMk_left _
  have hk : Continuous (fun k : ℝ => (a.1, k, a.2.2)) :=
    (Continuous.prodMk_right _).comp (Continuous.prodMk_left _)
  have hz : Continuous (fun z : ℝ => (a.1, a.2.1, z)) :=
    (Continuous.prodMk_right _).comp (Continuous.prodMk_right _)
  exact ⟨(he.comp_tendsto (ht.tendsto a.1)).deriv_eq,
    (he.comp_tendsto (hk.tendsto a.2.1)).deriv_eq,
    (he.comp_tendsto (hz.tendsto a.2.2)).deriv_eq⟩

theorem direction_iff (ha : a ∈ thickening δ K) :
    ReadingDirectionBound P ε g a ↔ ReadingDirectionBound P ε f a := by
  obtain ⟨ht, hk, hz⟩ := hg.derivs_eq ha
  unfold ReadingDirectionBound readingAngularRate
  rw [ht, hk, hz, (hg.eventuallyEq ha).eq_of_nhds]

theorem readingDerivK_nonneg (hk : ReadingKSecantNonneg f) (ha : a ∈ thickening δ K) :
    0 ≤ readingDerivK g a := by
  rw [(hg.derivs_eq ha).2.1]
  exact hk.readingDerivK_nonneg (hg.thickening_subset ha)

theorem exists_abs_le (hK : IsCompact K) :
    ∃ B > 0, ∀ a ∈ cthickening δ K, |readingMap g a| ≤ B := by
  have hc := (hK.cthickening (r := δ)).image hg.lipschitz.continuous
  obtain ⟨B, hB, h⟩ := hc.isBounded.exists_pos_norm_le
  exact ⟨B, hB, fun _ ha => (Real.norm_eq_abs _).symm.trans_le (h _ (mem_image_of_mem _ ha))⟩

theorem abs_derivs_le (a : ℝ × ℝ × ℝ) :
    |readingDerivT g a| ≤ L ∧ |readingDerivK g a| ≤ L ∧ |readingDerivZ g a| ≤ L := by
  have ht := hg.lipschitz.comp (LipschitzWith.prodMk_right a.2)
  have h := hg.lipschitz.comp (LipschitzWith.prodMk_left a.1)
  rw [mul_one] at ht h
  have hk := h.comp (LipschitzWith.prodMk_right a.2.2)
  have hz := h.comp (LipschitzWith.prodMk_left a.2.1)
  rw [mul_one] at hk hz
  simp only [← Real.norm_eq_abs]
  exact ⟨norm_deriv_le_of_lipschitz ht, norm_deriv_le_of_lipschitz hk,
    norm_deriv_le_of_lipschitz hz⟩

theorem measurable_derivs :
    Measurable (readingDerivT g) ∧ Measurable (readingDerivK g) ∧ Measurable (readingDerivZ g) := by
  have hc := hg.lipschitz.continuous
  have ht : Continuous (Function.uncurry (fun b : ℝ × ℝ => fun t => g t b.1 b.2)) :=
    hc.comp continuous_swap
  have hk : Continuous (Function.uncurry (fun b : ℝ × ℝ => fun k => g b.1 k b.2)) :=
    hc.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  have hz : Continuous (Function.uncurry (fun b : ℝ × ℝ => g b.1 b.2)) :=
    hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact ⟨(measurable_deriv_with_param ht).comp measurable_swap,
    (measurable_deriv_with_param hk).comp
      ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst),
    (measurable_deriv_with_param hz).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)⟩

theorem ae_differentiableAt : ∀ᵐ a ∂volume, DifferentiableAt ℝ (readingMap g) a :=
  hg.lipschitz.ae_differentiableAt

theorem ae_tests (hs : ReadingSquaredBoundAE P f) (hP : 1 ≤ P) (hk : ReadingKSecantNonneg f) :
    ∀ᵐ a ∂volume.restrict (thickening δ K), DifferentiableAt ℝ (readingMap g) a ∧
      0 ≤ readingDerivK g a ∧ ReadingDirectionBound P 0 g a := by
  filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet,
    ae_restrict_of_ae hg.ae_differentiableAt,
    ae_restrict_of_ae_restrict_of_subset hg.thickening_subset (hs.tests hP hk)] with a ha hd h
  rw [(hg.derivs_eq ha).2.1, hg.direction_iff ha]
  exact ⟨hd, h⟩

theorem ae_differentiableAt_sub (a : ℝ × ℝ × ℝ) :
    ∀ᵐ h ∂volume, DifferentiableAt ℝ (readingMap g) (a - h) :=
  (volume.measurePreserving_sub_left a).quasiMeasurePreserving.ae hg.ae_differentiableAt

theorem ae_tests_sub (hs : ReadingSquaredBoundAE P f) (hP : 1 ≤ P) (hk : ReadingKSecantNonneg f)
    (ha : a ∈ K) {r : ℝ} (hr : r < δ) :
    ∀ᵐ h ∂volume.restrict (closedBall 0 r), DifferentiableAt ℝ (readingMap g) (a - h) ∧
      0 ≤ readingDerivK g (a - h) ∧ ReadingDirectionBound P 0 g (a - h) := by
  have ht := (ae_restrict_iff' isOpen_thickening.measurableSet).mp (hg.ae_tests hs hP hk)
  rw [ae_restrict_iff' measurableSet_closedBall]
  filter_upwards [(volume.measurePreserving_sub_left a).quasiMeasurePreserving.ae ht] with h hh
  intro hb
  apply hh
  exact mem_thickening_iff.mpr ⟨a, ha, (dist_self_sub_left a h).trans_lt
    ((mem_closedBall_zero_iff.mp hb).trans_lt hr)⟩

end ReadingExtensionOn

end DelaunayDirect.TerminalRefinement
