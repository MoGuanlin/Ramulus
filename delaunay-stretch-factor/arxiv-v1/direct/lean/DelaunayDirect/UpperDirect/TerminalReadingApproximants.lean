module

public import DelaunayDirect.UpperDirect.TerminalReadingCoefficients
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Set Metric MeasureTheory Filter
open scoped NNReal Topology

section

variable {E : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E] (μ : Measure E)

def shiftBallMeasure (r : ℝ) : Measure E :=
  (μ (closedBall 0 r))⁻¹ • μ.restrict (closedBall 0 r)

theorem shiftBallMeasure_absolutelyContinuous (r : ℝ) :
    shiftBallMeasure μ r ≪ μ.restrict (closedBall 0 r) :=
  Measure.smul_absolutelyContinuous

theorem isProbabilityMeasure_shiftBallMeasure [ProperSpace E] [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (shiftBallMeasure μ r) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (measure_closedBall_pos μ 0 hr).ne' measure_closedBall_lt_top.ne

end

variable {f g : ℝ → ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {δ r P ε : ℝ} {L : ℝ≥0}

theorem eventually_small_shiftRadius (hδ : 0 < δ) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ ∧ C * r < ε := by
  have ht : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  rw [mul_zero] at ht
  exact Eventually.and (Ioo_mem_nhdsGT hδ) (ht.eventually (gt_mem_nhds hε))

namespace ReadingExtensionOn

variable (hg : ReadingExtensionOn f g K δ L)
include hg

theorem average {μ : Measure (ℝ × ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume.restrict (closedBall 0 r)) (hr : r ∈ Ioo 0 δ) :
    ReadingExtensionOn (readingAverage f μ) (readingAverage g μ) K (δ - r) L where
  pos := sub_pos.mpr hr.2
  inside := (cthickening_mono (sub_le_self δ hr.1.le) K).trans hg.inside
  lipschitz := hg.lipschitz_readingAverage hμ
  eqOn := by
    have hsub := cthickening_cthickening_subset hr.1.le (sub_pos.mpr hr.2).le K
    rw [add_comm, sub_add_cancel] at hsub
    intro a ha
    rw [readingMap_readingAverage, readingMap_readingAverage]
    apply integral_congr_ae
    filter_upwards [ae_mem_shiftBall hμ] with h hh
    exact hg.eqOn (hsub (mem_cthickening_of_dist_le _ a r _ ha
      ((dist_self_sub_left a h).trans_le (mem_closedBall_zero_iff.mp hh))))

theorem transfer_approximation {u : ℝ → ℝ → ℝ → ℝ} (h : ReadingApproximationOn P ε u g K) :
    ReadingApproximationOn P ε u f K := by
  have he : EqOn (readingMap g) (readingMap f) K := hg.eqOn.mono (self_subset_cthickening K)
  have hi := self_subset_thickening hg.pos K
  refine
    { close := ?_
      locallyLipschitz := ?_
      differentiable := fun a ha =>
        (h.differentiable a ha).congr_of_eventuallyEq (hg.eventuallyEq (hi ha)).symm
      nonnegK := fun a ha => (h.nonnegK a ha).trans_eq (hg.derivs_eq (hi ha)).2.1
      direction := fun a ha => (hg.direction_iff (hi ha)).mp (h.direction a ha) }
  · intro a ha
    rw [← he ha]
    exact h.close a ha
  · intro a ha
    refine ⟨L, K, self_mem_nhdsWithin, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    rw [← he hx, ← he hy]
    exact hg.lipschitz.dist_le_mul x y

end ReadingExtensionOn

namespace ReadingLocallyLipschitz

variable (hf : ReadingLocallyLipschitz f)
include hf

variable (hs : ReadingSquaredBoundAE P f) (hP : 1 ≤ P) (hk : ReadingKSecantNonneg f)
include hs hP hk

theorem eventually_readingApproximationOn (hK : IsCompact K) (hsub : K ⊆ readingOpenBox)
    (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ReadingApproximationOn P ε f
      (readingAverage f (shiftBallMeasure volume r)) K := by
  obtain ⟨δ, L, g, hg⟩ := hf.exists_extension hK hsub
  obtain ⟨C, _, h⟩ := hg.exists_readingApproximationOn_readingAverage hK hs hP hk
  filter_upwards [eventually_small_shiftRadius hg.pos C hε] with r hr
  have := isProbabilityMeasure_shiftBallMeasure (volume : Measure (ℝ × ℝ × ℝ)) hr.1.1
  have hμ := shiftBallMeasure_absolutelyContinuous (volume : Measure (ℝ × ℝ × ℝ)) r
  exact (hg.average hμ hr.1).transfer_approximation (h hr.1.1 hr.1.2 hr.2.le hμ)

theorem hasReadingApproximants : HasReadingApproximants P f := by
  intro K hK hsub ε hε
  obtain ⟨r, hr⟩ := (hf.eventually_readingApproximationOn hs hP hk hK hsub hε).exists
  exact ⟨readingAverage f (shiftBallMeasure volume r), hr⟩

theorem triangleComparison : TriangleComparison P (readSide f) :=
  (hf.hasReadingApproximants hs hP hk).triangleComparison hf

end ReadingLocallyLipschitz

end DelaunayDirect.TerminalRefinement
