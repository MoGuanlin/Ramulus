module

public import DelaunayDirect.WeakPrice.IntegratedErrors.CappedCompactness
public import DelaunayDirect.WeakPrice.IntegratedErrors.SlackBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Filter MeasureTheory
open scoped Topology

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m}

theorem integrableOn_E (hp : p.Feasible) : IntegrableOn (E p.interpolant p.V) Q :=
  hp.integrableOn_E_add_M.integrable.mono_nonneg
    (measurable_E p.continuous_interpolant p.V).aestronglyMeasurable
    (Eventually.of_forall (E_nonneg _ _))
    (Eventually.of_forall fun P => le_add_of_nonneg_right (M_nonneg _ P))

theorem integrableOn_M (hp : p.Feasible) : IntegrableOn (M p.interpolant) Q :=
  hp.integrableOn_E_add_M.integrable.mono_nonneg
    (measurable_M p.continuous_interpolant).aestronglyMeasurable
    (Eventually.of_forall (M_nonneg _))
    (Eventually.of_forall fun P => le_add_of_nonneg_left (E_nonneg _ _ P))

end Trial.Feasible

variable {ι : Type*} {L : Filter ι} {m : ι → ℕ} {p : ∀ i, Trial (m i)}

namespace Trial

theorem tendsto_slack_bound_of_tendsto_J (hm : Tendsto m L atTop)
    (hJ : Tendsto (fun i => (p i).J) L (𝓝 0)) :
    Tendsto (fun i => (p i).J + 10 ^ 4 * (1 + (p i).J) / (m i : ℝ) ^ 2) L (𝓝 0) := by
  have hlevel : Tendsto (fun i => (m i : ℝ)) L atTop := tendsto_natCast_atTop_iff.mpr hm
  have hgrid := ((hJ.const_add 1).const_mul (10 ^ 4)).div_atTop
    (hlevel.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0))
  simpa only [add_zero] using hJ.add hgrid

theorem Feasible.tendsto_A_of_tendsto_J (hm : Tendsto m L atTop)
    (hp : ∀ᶠ i in L, (p i).Feasible) (hJ : Tendsto (fun i => (p i).J) L (𝓝 0)) :
    Tendsto (fun i => A (p i).interpolant (p i).V) L (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => A_nonneg _ _)
    (hp.mono fun _ hi => hi.A_le_slack_bound) (tendsto_slack_bound_of_tendsto_J hm hJ)

namespace Capped

variable (hm : Tendsto m L atTop) (hp : ∀ᶠ i in L, (p i).Capped)

include hm hp

theorem tendsto_J_zero : Tendsto (fun i => (p i).J) L (𝓝 0) :=
  squeeze_zero' (hp.mono fun _ hi => hi.toFeasible.J_nonneg) (hp.mono fun _ hi => hi.cap)
    ((tendsto_const_div_atTop_nhds_zero_nat (10 ^ 4 : ℝ)).comp hm)

theorem tendsto_A_zero : Tendsto (fun i => A (p i).interpolant (p i).V) L (𝓝 0) :=
  Feasible.tendsto_A_of_tendsto_J hm (hp.mono fun _ hi => hi.toFeasible) (tendsto_J_zero hm hp)

end Capped

end Trial

theorem exists_minimizers_tendsto_A_zero {U₀ : ℝ} (hW : ∃ f, IsWeakReading f U₀)
    (hm : ∀ i, 2 ≤ m i) (ht : Tendsto m L atTop) :
    ∃ p : ∀ i, Trial (m i), (∀ i, (p i).Capped) ∧ (∀ i, (p i).V = ν (m i)) ∧
      Tendsto (fun i => A (p i).interpolant (ν (m i))) L (𝓝 0) := by
  have h : ∀ i, ∃ q : Trial (m i), q.Capped ∧ q.V = ν (m i) :=
    fun i => ν_mem_cappedPrices hW (hm i)
  obtain ⟨p, hp⟩ := Classical.skolem.mp h
  have hc := fun i => (hp i).1
  have he := fun i => (hp i).2
  refine ⟨p, hc, he, ?_⟩
  simpa only [he] using Trial.Capped.tendsto_A_zero ht (Eventually.of_forall hc)

end DelaunayDirect.WeakPrice.IntegratedErrors
