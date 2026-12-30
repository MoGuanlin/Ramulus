module

public import DelaunayDirect.WeakPrice.Equivalence.EqualSignIntersection
import DelaunayDirect.UpperDirect.TerminalReadingExtension
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set Metric MeasureTheory Filter
open scoped NNReal Topology

variable {V δ d : ℝ} {L : ℝ≥0} {w g : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)} {y : ℝ × ℝ}

theorem Candidate.abs_le (hw : Candidate V w) {a r : ℝ} (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Icc (-1 : ℝ) 1) : |w a r| ≤ 1 + V := by
  obtain ⟨hl, hu, _⟩ := hw.2.2.2 a ha
  obtain ⟨s, hs, he, hd⟩ : ∃ s ∈ Icc (-1 : ℝ) 1, |w a s| = 1 ∧ |r - s| ≤ 1 := by
    rcases le_total r 0 with h | h
    · refine ⟨-1, left_mem_Icc.mpr (neg_le_self zero_le_one), by rw [hl, abs_neg, abs_one], ?_⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr hr.1), sub_neg_eq_add, add_le_iff_nonpos_left]
    · refine ⟨1, right_mem_Icc.mpr (neg_le_self zero_le_one), by rw [hu, abs_one], ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
      exact sub_le_self _ h
  rw [← sub_le_iff_le_add', ← he]
  exact (abs_sub_abs_le_abs_sub _ _).trans ((hw.abs_sub_le ha hr hs).trans
    (mul_le_of_le_one_right (zero_le_one.trans hw.1.1) hd))

structure DirectionalExtensionOn (w g : ℝ → ℝ → ℝ) (K : Set (ℝ × ℝ))
    (δ : ℝ) (L : ℝ≥0) : Prop where
  pos : 0 < δ
  inside : cthickening δ K ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1
  lipschitz : LipschitzWith L (Function.uncurry g)
  eqOn : EqOn (Function.uncurry g) (Function.uncurry w) (cthickening δ K)

theorem Candidate.exists_directionalExtension (hw : Candidate V w)
    (hK : IsCompact K) (hsub : K ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1) :
    ∃ δ L g, DirectionalExtensionOn w g K δ L := by
  obtain ⟨δ, hδ, hs, L, G, hG, he⟩ :=
    TerminalRefinement.exists_lipschitz_extension_cthickening hK
      (isOpen_Ioo.prod isOpen_Ioo) hsub (hw.2.1.mono (prod_mono_right Ioo_subset_Icc_self))
  exact ⟨δ, L, Function.curry G, hδ, hs, hG, he⟩

theorem isAddHaarMeasure_planeVolume :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

attribute [local instance] isAddHaarMeasure_planeVolume

namespace DirectionalExtensionOn

variable (hg : DirectionalExtensionOn w g K δ L)
include hg

theorem abs_le (hw : Candidate V w) (hy : y ∈ cthickening δ K) :
    |Function.uncurry g y| ≤ 1 + V := by
  rw [hg.eqOn hy]
  exact hw.abs_le (hg.inside hy).1 (Ioo_subset_Icc_self (hg.inside hy).2)

theorem thickening_subset : thickening δ K ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1 :=
  (thickening_subset_cthickening δ K).trans hg.inside

theorem eventuallyEq (hy : y ∈ thickening δ K) :
    Function.uncurry g =ᶠ[𝓝 y] Function.uncurry w :=
  hg.eqOn.eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp (thickening_subset_interior_cthickening δ K hy))

theorem fderiv_eq (hy : y ∈ thickening δ K) :
    fderiv ℝ (Function.uncurry g) y = fderiv ℝ (Function.uncurry w) y :=
  (hg.eventuallyEq hy).fderiv_eq

theorem derivs_eq (hy : y ∈ thickening δ K) :
    deriv (fun a => g a y.2) y.1 = deriv (fun a => w a y.2) y.1 ∧
    deriv (g y.1) y.2 = deriv (w y.1) y.2 := by
  have he := hg.eventuallyEq hy
  have ha : Continuous (fun a : ℝ => (a, y.2)) := Continuous.prodMk_left _
  have hr : Continuous (fun r : ℝ => (y.1, r)) := Continuous.prodMk_right _
  exact ⟨(he.comp_tendsto (ha.tendsto y.1)).deriv_eq,
    (he.comp_tendsto (hr.tendsto y.2)).deriv_eq⟩

theorem JRate_eq (hy : y ∈ thickening δ K) (ν : ℝ) :
    JRate g y.1 y.2 ν = JRate w y.1 y.2 ν := by
  have he : g y.1 y.2 = w y.1 y.2 := (hg.eventuallyEq hy).eq_of_nhds
  rw [JRate, JRate, he, (hg.derivs_eq hy).1, (hg.derivs_eq hy).2]

theorem abs_derivs_le (y : ℝ × ℝ) :
    |deriv (fun a => g a y.2) y.1| ≤ L ∧ |deriv (g y.1) y.2| ≤ L := by
  have ha := hg.lipschitz.comp (LipschitzWith.prodMk_right y.2)
  have hr := hg.lipschitz.comp (LipschitzWith.prodMk_left y.1)
  rw [mul_one] at ha hr
  simp only [← Real.norm_eq_abs]
  exact ⟨norm_deriv_le_of_lipschitz ha, norm_deriv_le_of_lipschitz hr⟩

theorem measurable_derivs :
    Measurable (fun y : ℝ × ℝ => deriv (fun a => g a y.2) y.1) ∧
    Measurable (fun y : ℝ × ℝ => deriv (g y.1) y.2) := by
  have hc := hg.lipschitz.continuous
  have ha : Continuous (Function.uncurry (fun r a => g a r)) := hc.comp continuous_swap
  exact ⟨(measurable_deriv_with_param ha).comp measurable_swap, measurable_deriv_with_param hc⟩

theorem ae_differentiableAt : ∀ᵐ y ∂volume, DifferentiableAt ℝ (Function.uncurry g) y :=
  hg.lipschitz.ae_differentiableAt

theorem ae_tests (ht : DirectionalTests V w) :
    ∀ᵐ y ∂volume.restrict (thickening δ K), DifferentiableAt ℝ (Function.uncurry g) y ∧
      ∀ ν : ℝ, 0 ≤ JRate g y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet,
    ae_restrict_of_ae hg.ae_differentiableAt,
    ae_restrict_of_ae_restrict_of_subset hg.thickening_subset ht] with y hy hd h
  refine ⟨hd, fun ν => ?_⟩
  rw [hg.JRate_eq hy]
  exact h.2.2 ν

theorem ae_differentiableAt_sub (y : ℝ × ℝ) :
    ∀ᵐ h ∂volume, DifferentiableAt ℝ (Function.uncurry g) (y - h) :=
  (volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae hg.ae_differentiableAt

omit hg in
theorem mapsTo_sub_thickening (hy : y ∈ K) (hd : d < δ) :
    MapsTo (fun h => y - h) (closedBall 0 d) (thickening δ K) :=
  fun h hh => mem_thickening_iff.mpr ⟨y, hy, (dist_self_sub_left y h).trans_lt
    ((mem_closedBall_zero_iff.mp hh).trans_lt hd)⟩

theorem ae_tests_sub (ht : DirectionalTests V w) (hy : y ∈ K) (hd : d < δ) :
    ∀ᵐ h ∂volume.restrict (closedBall 0 d), DifferentiableAt ℝ (Function.uncurry g) (y - h) ∧
      ∀ ν : ℝ, 0 ≤ JRate g (y - h).1 (y - h).2 ν + V * markSpeed (y - h).1 (y - h).2 ν :=
  ((volume.measurePreserving_sub_left y).quasiMeasurePreserving.restrict
    (mapsTo_sub_thickening hy hd)).ae (hg.ae_tests ht)

end DirectionalExtensionOn

end DelaunayDirect.SaturatedPrice
