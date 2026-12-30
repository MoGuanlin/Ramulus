module

public import DelaunayDirect.WeakPrice.Equivalence.DirectionalExtension
public import DelaunayDirect.UpperDirect.TerminalReadingApproximants
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set Metric MeasureTheory Filter
open scoped NNReal Topology
open TerminalRefinement (shiftAverage integrable_shift hasFDerivAt_shiftAverage
  lipschitzWith_shiftAverage abs_shiftAverage_sub_le shiftBallMeasure
  isProbabilityMeasure_shiftBallMeasure shiftBallMeasure_absolutelyContinuous
  eventually_small_shiftRadius)

def directionalAverage (g : ℝ → ℝ → ℝ) (μ : Measure (ℝ × ℝ)) (a r : ℝ) : ℝ :=
  shiftAverage (Function.uncurry g) μ (a, r)

theorem uncurry_directionalAverage (g : ℝ → ℝ → ℝ) (μ : Measure (ℝ × ℝ)) (y : ℝ × ℝ) :
    Function.uncurry (directionalAverage g μ) y = ∫ h, Function.uncurry g (y - h) ∂μ := rfl

namespace DirectionalExtensionOn

variable {w g : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)} {δ d : ℝ} {L : ℝ≥0}
  {μ : Measure (ℝ × ℝ)} {y : ℝ × ℝ}

theorem ae_mem_shiftBall (hμ : μ ≪ volume.restrict (closedBall 0 d)) :
    ∀ᵐ h ∂μ, h ∈ closedBall 0 d :=
  (ae_restrict_mem measurableSet_closedBall).filter_mono hμ.ae_le

theorem ae_sub_mem_thickening (hμ : μ ≪ volume.restrict (closedBall 0 d))
    (hy : y ∈ K) (hd : d < δ) : ∀ᵐ h ∂μ, y - h ∈ thickening δ K :=
  (ae_mem_shiftBall hμ).mono fun _ hh => mapsTo_sub_thickening hy hd hh

variable (hg : DirectionalExtensionOn w g K δ L)
include hg

theorem integrable_derivs_sub [IsFiniteMeasure μ] (y : ℝ × ℝ) :
    Integrable (fun h => deriv (fun a => g a (y - h).2) (y - h).1) μ ∧
    Integrable (fun h => deriv (g (y - h).1) (y - h).2) μ := by
  have hi {D : ℝ × ℝ → ℝ} (hm : Measurable D) (hb : ∀ z, |D z| ≤ L) :
      Integrable (fun h => D (y - h)) μ := by
    refine (integrable_const (L : ℝ)).mono'
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun h => (Real.norm_eq_abs _).trans_le (hb (y - h))
  obtain ⟨ha, hr⟩ := hg.measurable_derivs
  exact ⟨hi ha (fun z => (hg.abs_derivs_le z).1), hi hr (fun z => (hg.abs_derivs_le z).2)⟩

variable (hμ : μ ≪ volume.restrict (closedBall 0 d))
include hμ

theorem ae_differentiableAt_shift (y : ℝ × ℝ) :
    ∀ᵐ h ∂μ, DifferentiableAt ℝ (Function.uncurry g) (y - h) :=
  (hg.ae_differentiableAt_sub y).filter_mono (hμ.trans Measure.absolutelyContinuous_restrict).ae_le

section

variable [IsFiniteMeasure μ]

theorem integrable_uncurry_sub (y : ℝ × ℝ) :
    Integrable (fun h => Function.uncurry g (y - h)) μ :=
  integrable_shift hg.lipschitz.continuous (ae_mem_shiftBall hμ) y

theorem integrable_fderiv_sub (y : ℝ × ℝ) :
    Integrable (fun h => fderiv ℝ (Function.uncurry g) (y - h)) μ :=
  (hasFDerivAt_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)
    (hg.ae_differentiableAt_shift hμ y)).1

theorem hasFDerivAt_directionalAverage (y : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry (directionalAverage g μ))
      (∫ h, fderiv ℝ (Function.uncurry g) (y - h) ∂μ) y :=
  (hasFDerivAt_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)
    (hg.ae_differentiableAt_shift hμ y)).2

theorem differentiable_directionalAverage :
    Differentiable ℝ (Function.uncurry (directionalAverage g μ)) :=
  fun y => (hg.hasFDerivAt_directionalAverage hμ y).differentiableAt

theorem fderiv_directionalAverage_apply (y v : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry (directionalAverage g μ)) y v =
      ∫ h, fderiv ℝ (Function.uncurry g) (y - h) v ∂μ := by
  rw [(hg.hasFDerivAt_directionalAverage hμ y).fderiv,
    ContinuousLinearMap.integral_apply (hg.integrable_fderiv_sub hμ y)]

theorem hasDerivAt_directionalAverage (y : ℝ × ℝ) :
    HasDerivAt (fun a => directionalAverage g μ a y.2)
      (∫ h, deriv (fun a => g a (y - h).2) (y - h).1 ∂μ) y.1 ∧
    HasDerivAt (directionalAverage g μ y.1) (∫ h, deriv (g (y - h).1) (y - h).2 ∂μ) y.2 := by
  obtain ⟨ha, hr⟩ := hasDerivAt_partials (hg.differentiable_directionalAverage hμ y)
  have hs := hg.ae_differentiableAt_shift hμ y
  refine ⟨ha.congr_deriv ?_, hr.congr_deriv ?_⟩
  · rw [hg.fderiv_directionalAverage_apply hμ]
    exact integral_congr_ae (hs.mono fun _ h => (hasDerivAt_partials h).1.deriv.symm)
  · rw [hg.fderiv_directionalAverage_apply hμ]
    exact integral_congr_ae (hs.mono fun _ h => (hasDerivAt_partials h).2.deriv.symm)

theorem derivs_directionalAverage (y : ℝ × ℝ) :
    deriv (fun a => directionalAverage g μ a y.2) y.1 =
      (∫ h, deriv (fun a => g a (y - h).2) (y - h).1 ∂μ) ∧
    deriv (directionalAverage g μ y.1) y.2 = ∫ h, deriv (g (y - h).1) (y - h).2 ∂μ := by
  obtain ⟨ha, hr⟩ := hg.hasDerivAt_directionalAverage hμ y
  exact ⟨ha.deriv, hr.deriv⟩

theorem directionalAverage_eq_on (hy : y ∈ K) (hd : d < δ) :
    Function.uncurry (directionalAverage g μ) y = (∫ h, Function.uncurry w (y - h) ∂μ) ∧
    deriv (fun a => directionalAverage g μ a y.2) y.1 =
      (∫ h, deriv (fun a => w a (y - h).2) (y - h).1 ∂μ) ∧
    deriv (directionalAverage g μ y.1) y.2 = ∫ h, deriv (w (y - h).1) (y - h).2 ∂μ := by
  have hs := ae_sub_mem_thickening hμ hy hd
  obtain ⟨ha, hr⟩ := hg.derivs_directionalAverage hμ y
  rw [uncurry_directionalAverage, ha, hr]
  exact ⟨integral_congr_ae (hs.mono fun _ h => (hg.eventuallyEq h).eq_of_nhds),
    integral_congr_ae (hs.mono fun _ h => (hg.derivs_eq h).1),
    integral_congr_ae (hs.mono fun _ h => (hg.derivs_eq h).2)⟩

end

variable [IsProbabilityMeasure μ]

theorem lipschitz_directionalAverage :
    LipschitzWith L (Function.uncurry (directionalAverage g μ)) :=
  lipschitzWith_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)

theorem abs_directionalAverage_sub_le (hy : y ∈ K) :
    |Function.uncurry (directionalAverage g μ) y - Function.uncurry w y| ≤ L * d := by
  rw [← hg.eqOn (self_subset_cthickening K hy)]
  exact abs_shiftAverage_sub_le hg.lipschitz (ae_mem_shiftBall hμ) y

theorem abs_directionalAverage_sub_le_on (hy : y ∈ K) (hd : d < δ) :
    |Function.uncurry (directionalAverage w μ) y - Function.uncurry w y| ≤ L * d := by
  rw [uncurry_directionalAverage, ← (hg.directionalAverage_eq_on hμ hy hd).1]
  exact hg.abs_directionalAverage_sub_le hμ hy

theorem average (hd : d ∈ Ioo 0 δ) :
    DirectionalExtensionOn (directionalAverage w μ) (directionalAverage g μ) K (δ - d) L where
  pos := sub_pos.mpr hd.2
  inside := (cthickening_mono (sub_le_self δ hd.1.le) K).trans hg.inside
  lipschitz := hg.lipschitz_directionalAverage hμ
  eqOn := by
    have hs := cthickening_cthickening_subset hd.1.le (sub_pos.mpr hd.2).le K
    rw [add_comm, sub_add_cancel] at hs
    intro z hz
    rw [uncurry_directionalAverage, uncurry_directionalAverage]
    apply integral_congr_ae
    filter_upwards [ae_mem_shiftBall hμ] with h hh
    exact hg.eqOn (hs (mem_cthickening_of_dist_le _ z d _ hz
      ((dist_self_sub_left z h).trans_le (mem_closedBall_zero_iff.mp hh))))

theorem hasFDerivAt_directionalAverage_on (hy : y ∈ K) (hd : d ∈ Ioo 0 δ) :
    HasFDerivAt (Function.uncurry (directionalAverage w μ))
      (∫ h, fderiv ℝ (Function.uncurry w) (y - h) ∂μ) y := by
  have he := hg.average hμ hd
  have hs := ae_sub_mem_thickening hμ hy hd.2
  rw [← integral_congr_ae (hs.mono fun _ h => hg.fderiv_eq h)]
  exact (hg.hasFDerivAt_directionalAverage hμ y).congr_of_eventuallyEq
    (he.eventuallyEq (self_subset_thickening he.pos K hy)).symm

end DirectionalExtensionOn

end DelaunayDirect.SaturatedPrice
