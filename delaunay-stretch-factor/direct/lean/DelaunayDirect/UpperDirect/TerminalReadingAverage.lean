module

public import DelaunayDirect.UpperDirect.TerminalReadingExtension
public import DelaunayDirect.UpperDirect.TerminalUnitIncrement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Set Metric MeasureTheory Filter
open scoped NNReal

section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  {u : E → ℝ} {μ : Measure E} {r : ℝ} {L : ℝ≥0}

def shiftAverage (u : E → ℝ) (μ : Measure E) (a : E) : ℝ :=
  ∫ h, u (a - h) ∂μ

variable [BorelSpace E] [ProperSpace E]

theorem integrable_shift [IsFiniteMeasure μ] (hu : Continuous u)
    (hb : ∀ᵐ h ∂μ, h ∈ closedBall 0 r) (a : E) :
    Integrable (fun h => u (a - h)) μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hb]
  exact (hu.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 r)

variable [IsProbabilityMeasure μ]

theorem lipschitzWith_shiftAverage (hu : LipschitzWith L u)
    (hb : ∀ᵐ h ∂μ, h ∈ closedBall 0 r) :
    LipschitzWith L (shiftAverage u μ) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun a b => ?_
  rw [shiftAverage, shiftAverage, ← integral_sub (integrable_shift hu.continuous hb a)
    (integrable_shift hu.continuous hb b)]
  have hbound : ∀ᵐ h ∂μ, ‖u (a - h) - u (b - h)‖ ≤ L * ‖a - b‖ :=
    Eventually.of_forall fun h => by
      simpa only [sub_sub_sub_cancel_right] using hu.norm_sub_le (a - h) (b - h)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound

theorem abs_shiftAverage_sub_le (hu : LipschitzWith L u)
    (hb : ∀ᵐ h ∂μ, h ∈ closedBall 0 r) (a : E) :
    |shiftAverage u μ a - u a| ≤ L * r := by
  have hbound : ∀ᵐ h ∂μ, ‖u (a - h) - u a‖ ≤ L * r := by
    filter_upwards [hb] with h hh
    rw [← dist_eq_norm]
    refine (hu.dist_le_mul _ _).trans ?_
    rw [dist_self_sub_left]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hh) L.coe_nonneg
  have hi := norm_integral_le_of_norm_le_const hbound
  rw [integral_sub (integrable_shift hu.continuous hb a) (integrable_const _),
    integral_const, probReal_univ, one_smul, mul_one, Real.norm_eq_abs] at hi
  exact hi

end

theorem hasFDerivAt_shiftAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} {μ : Measure E} [IsFiniteMeasure μ] {r : ℝ} {L : ℝ≥0} {a : E}
    (hu : LipschitzWith L u) (hb : ∀ᵐ h ∂μ, h ∈ closedBall 0 r)
    (hd : ∀ᵐ h ∂μ, DifferentiableAt ℝ u (a - h)) :
    Integrable (fun h => fderiv ℝ u (a - h)) μ ∧
      HasFDerivAt (shiftAverage u μ) (∫ h, fderiv ℝ u (a - h) ∂μ) a := by
  refine hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun x h => u (x - h)) (F' := fun h => fderiv ℝ u (a - h))
    (bound := fun _ => (L : ℝ)) univ_mem
    (fun x _ => (integrable_shift hu.continuous hb x).aestronglyMeasurable)
    (integrable_shift hu.continuous hb a) ?_ ?_ (integrable_const _) ?_
  · exact ((measurable_fderiv ℝ u).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun h x _ => by
      simpa only [sub_sub_sub_cancel_right] using hu.norm_sub_le (x - h) (a - h)
  · filter_upwards [hd] with h hh
    exact hh.hasFDerivAt.comp a (hasFDerivAt_sub_const h)

def readingAverage (g : ℝ → ℝ → ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)) (t k z : ℝ) : ℝ :=
  shiftAverage (readingMap g) μ (t, k, z)

theorem readingMap_readingAverage (g : ℝ → ℝ → ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ))
    (a : ℝ × ℝ × ℝ) :
    readingMap (readingAverage g μ) a = ∫ h, readingMap g (a - h) ∂μ := rfl

variable {f g : ℝ → ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {δ r : ℝ} {L : ℝ≥0}
  {μ : Measure (ℝ × ℝ × ℝ)} {a : ℝ × ℝ × ℝ}

theorem ae_mem_shiftBall (hμ : μ ≪ volume.restrict (closedBall 0 r)) :
    ∀ᵐ h ∂μ, h ∈ closedBall 0 r :=
  (ae_restrict_mem measurableSet_closedBall).filter_mono hμ.ae_le

theorem ae_sub_mem_thickening (hμ : μ ≪ volume.restrict (closedBall 0 r))
    (ha : a ∈ K) (hr : r < δ) :
    ∀ᵐ h ∂μ, a - h ∈ thickening δ K := by
  filter_upwards [ae_mem_shiftBall hμ] with h hh
  exact mem_thickening_iff.mpr ⟨a, ha, (dist_self_sub_left a h).trans_lt
    ((mem_closedBall_zero_iff.mp hh).trans_lt hr)⟩

namespace ReadingExtensionOn

variable (hg : ReadingExtensionOn f g K δ L)
include hg

theorem integrable_derivs_sub [IsFiniteMeasure μ] (a : ℝ × ℝ × ℝ) :
    Integrable (fun h => readingDerivT g (a - h)) μ ∧
    Integrable (fun h => readingDerivK g (a - h)) μ ∧
    Integrable (fun h => readingDerivZ g (a - h)) μ := by
  have hi {D : ℝ × ℝ × ℝ → ℝ} (hm : Measurable D) (hb : ∀ x, |D x| ≤ L) :
      Integrable (fun h => D (a - h)) μ := by
    refine (integrable_const (L : ℝ)).mono'
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun h => (Real.norm_eq_abs _).trans_le (hb (a - h))
  obtain ⟨ht, hk, hz⟩ := hg.measurable_derivs
  exact ⟨hi ht (fun x => (hg.abs_derivs_le x).1), hi hk (fun x => (hg.abs_derivs_le x).2.1),
    hi hz (fun x => (hg.abs_derivs_le x).2.2)⟩

variable (hμ : μ ≪ volume.restrict (closedBall 0 r))
include hμ

theorem ae_differentiableAt_shift (a : ℝ × ℝ × ℝ) :
    ∀ᵐ h ∂μ, DifferentiableAt ℝ (readingMap g) (a - h) :=
  (hg.ae_differentiableAt_sub a).filter_mono (hμ.trans Measure.absolutelyContinuous_restrict).ae_le

section

variable [IsFiniteMeasure μ]

theorem integrable_readingMap_sub (a : ℝ × ℝ × ℝ) :
    Integrable (fun h => readingMap g (a - h)) μ :=
  integrable_shift hg.lipschitz.continuous (ae_mem_shiftBall hμ) a

theorem integrable_fderiv_sub (a : ℝ × ℝ × ℝ) :
    Integrable (fun h => fderiv ℝ (readingMap g) (a - h)) μ :=
  (hasFDerivAt_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)
    (hg.ae_differentiableAt_shift hμ a)).1

theorem hasFDerivAt_readingAverage (a : ℝ × ℝ × ℝ) :
    HasFDerivAt (readingMap (readingAverage g μ))
      (∫ h, fderiv ℝ (readingMap g) (a - h) ∂μ) a :=
  (hasFDerivAt_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)
    (hg.ae_differentiableAt_shift hμ a)).2

theorem differentiable_readingAverage :
    Differentiable ℝ (readingMap (readingAverage g μ)) :=
  fun a => (hg.hasFDerivAt_readingAverage hμ a).differentiableAt

theorem fderiv_readingAverage_apply (a v : ℝ × ℝ × ℝ) :
    fderiv ℝ (readingMap (readingAverage g μ)) a v =
      ∫ h, fderiv ℝ (readingMap g) (a - h) v ∂μ := by
  rw [(hg.hasFDerivAt_readingAverage hμ a).fderiv,
    ContinuousLinearMap.integral_apply (hg.integrable_fderiv_sub hμ a)]

theorem derivs_readingAverage (a : ℝ × ℝ × ℝ) :
    readingDerivT (readingAverage g μ) a = (∫ h, readingDerivT g (a - h) ∂μ) ∧
    readingDerivK (readingAverage g μ) a = (∫ h, readingDerivK g (a - h) ∂μ) ∧
    readingDerivZ (readingAverage g μ) a = (∫ h, readingDerivZ g (a - h) ∂μ) := by
  have he (u v w : ℝ) :
      u * readingDerivT (readingAverage g μ) a + v * readingDerivK (readingAverage g μ) a +
        w * readingDerivZ (readingAverage g μ) a =
      ∫ h, u * readingDerivT g (a - h) + v * readingDerivK g (a - h) +
        w * readingDerivZ g (a - h) ∂μ := by
    rw [← fderiv_readingMap_apply (hg.differentiable_readingAverage hμ a),
      hg.fderiv_readingAverage_apply hμ]
    apply integral_congr_ae
    filter_upwards [hg.ae_differentiableAt_shift hμ a] with h hd
    exact fderiv_readingMap_apply hd u v w
  simpa only [one_mul, zero_mul, zero_add, add_zero] using
    And.intro (he 1 0 0) (And.intro (he 0 1 0) (he 0 0 1))

theorem readingDerivK_readingAverage_nonneg (hk : ReadingKSecantNonneg f)
    (ha : a ∈ K) (hr : r < δ) :
    0 ≤ readingDerivK (readingAverage g μ) a := by
  rw [(hg.derivs_readingAverage hμ a).2.1]
  exact integral_nonneg_of_ae ((ae_sub_mem_thickening hμ ha hr).mono fun _ h =>
    hg.readingDerivK_nonneg hk h)

end

variable [IsProbabilityMeasure μ]

theorem lipschitz_readingAverage :
    LipschitzWith L (readingMap (readingAverage g μ)) :=
  lipschitzWith_shiftAverage hg.lipschitz (ae_mem_shiftBall hμ)

theorem abs_readingAverage_sub_le (ha : a ∈ K) :
    |readingMap (readingAverage g μ) a - readingMap f a| ≤ L * r := by
  rw [← hg.eqOn (self_subset_cthickening K ha)]
  exact abs_shiftAverage_sub_le hg.lipschitz (ae_mem_shiftBall hμ) a

theorem readingApproximationOn_of_direction {P ε : ℝ} (hk : ReadingKSecantNonneg f)
    (hr : r < δ) (hε : L * r ≤ ε)
    (hd : ∀ a ∈ K, ReadingDirectionBound P ε (readingAverage g μ) a) :
    ReadingApproximationOn P ε f (readingAverage g μ) K where
  close _ ha := (hg.abs_readingAverage_sub_le hμ ha).trans hε
  locallyLipschitz := (hg.lipschitz_readingAverage hμ).locallyLipschitz.locallyLipschitzOn
  differentiable a _ := hg.differentiable_readingAverage hμ a
  nonnegK _ ha := hg.readingDerivK_readingAverage_nonneg hμ hk ha hr
  direction := hd

end ReadingExtensionOn

end DelaunayDirect.TerminalRefinement
