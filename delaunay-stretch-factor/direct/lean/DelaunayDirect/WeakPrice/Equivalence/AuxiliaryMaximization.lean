module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPerimeter
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter
open scoped Topology

variable {M B n m : ℕ} {r₀ δ ξ : ℝ}

def tripleObjective (δ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  x.1 + δ * x.2.1 + δ ^ 2 * x.2.2

theorem continuous_tripleObjective (δ : ℝ) : Continuous (tripleObjective δ) :=
  (continuous_fst.add (continuous_snd.fst.const_mul δ)).add
    (continuous_snd.snd.const_mul (δ ^ 2))

namespace AuxiliaryTest

def objective (T : AuxiliaryTest n) (δ : ℝ) : ℝ := tripleObjective δ T.triple

theorem objective_eq (T : AuxiliaryTest n) (δ : ℝ) :
    T.objective δ = T.distance + δ * T.perimeter + δ ^ 2 * T.separatorSumSq := rfl

theorem distance_le_objective (T : AuxiliaryTest n) (hδ : 0 ≤ δ) :
    T.distance ≤ T.objective δ :=
  (le_add_of_nonneg_right (mul_nonneg hδ T.perimeter_nonneg)).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg δ) T.separatorSumSq_nonneg))

def Maximizes (T : AuxiliaryTest n) (M B : ℕ) (r₀ δ : ℝ) : Prop :=
  ⟨n, T⟩ ∈ thresholdFamily M B r₀ ∧
    IsMaxOn (tripleObjective δ) (thresholdTriples M B r₀) T.triple

variable {T : AuxiliaryTest n} {U : AuxiliaryTest m}

theorem Maximizes.objective_le (hT : T.Maximizes M B r₀ δ)
    (hU : ⟨m, U⟩ ∈ thresholdFamily M B r₀) :
    U.objective δ ≤ T.objective δ :=
  isMaxOn_iff.mp hT.2 U.triple ⟨⟨m, U⟩, hU, rfl⟩

theorem Maximizes.objective_le_of_distance_le (hT : T.Maximizes M B r₀ δ)
    (hc : U.boundary.charge M ≤ T.boundary.charge M) (hd : T.distance ≤ U.distance) :
    U.objective δ ≤ T.objective δ :=
  hT.objective_le ⟨hc.trans hT.1.1, hT.1.2.trans hd⟩

theorem eventually_lt_terminalDistance (T : AuxiliaryTest n) (hd : r₀ < T.distance) :
    ∀ᶠ p in 𝓝 T.develop, r₀ < T.boundary.terminalDistance p :=
  ((T.boundary.continuous_d_H T.boundary.source T.boundary.target).tendsto
    T.develop).eventually_const_lt hd

end AuxiliaryTest

def supPerimeter (M B : ℕ) (r₀ : ℝ) : ℝ :=
  sSup ((fun x => x.2.1) '' thresholdTriples M B r₀)

def supSeparatorSumSq (M B : ℕ) (r₀ : ℝ) : ℝ :=
  sSup ((fun x => x.2.2) '' thresholdTriples M B r₀)

namespace IsAuxiliaryThreshold

variable (hr : IsAuxiliaryThreshold M B r₀) {T : AuxiliaryTest n}
include hr

theorem exists_maximizer (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (δ : ℝ) :
    ∃ (n : ℕ) (T : AuxiliaryTest n), T.Maximizes M B r₀ δ := by
  obtain ⟨_, ⟨⟨n, T⟩, hT, rfl⟩, hmax⟩ :=
    (hr.isCompact_thresholdTriples hw hM).exists_isMaxOn hr.thresholdTriples_nonempty
      (continuous_tripleObjective δ).continuousOn
  exact ⟨n, T, hT, hmax⟩

theorem perimeter_le_supPerimeter (hw : weakPrices.Nonempty) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀) : T.perimeter ≤ supPerimeter M B r₀ :=
  le_csSup ((hr.isCompact_thresholdTriples hw hM).bddAbove_image
    (f := fun x => x.2.1) continuous_snd.fst.continuousOn) ⟨T.triple, ⟨⟨n, T⟩, hT, rfl⟩, rfl⟩

theorem separatorSumSq_le_supSeparatorSumSq (hw : weakPrices.Nonempty) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀) : T.separatorSumSq ≤ supSeparatorSumSq M B r₀ :=
  le_csSup ((hr.isCompact_thresholdTriples hw hM).bddAbove_image
    (f := fun x => x.2.2) continuous_snd.snd.continuousOn) ⟨T.triple, ⟨⟨n, T⟩, hT, rfl⟩, rfl⟩

theorem auxiliarySupremum_le_objective (hw : weakPrices.Nonempty) (hδ : 0 ≤ δ)
    (hT : T.Maximizes M B r₀ δ) : auxiliarySupremum M B ≤ T.objective δ := by
  apply (hr.isLUB hw).2
  rintro _ ⟨⟨m, U⟩, hU, rfl⟩
  exact (U.distance_le_objective hδ).trans (hT.objective_le hU)

theorem maximizer_distance_bounds (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (hδ : 0 ≤ δ)
    (hT : T.Maximizes M B r₀ δ) :
    auxiliarySupremum M B - δ * supPerimeter M B r₀ - δ ^ 2 * supSeparatorSumSq M B r₀ ≤
      T.distance ∧ T.distance ≤ auxiliarySupremum M B := by
  refine ⟨?_, (hr.isLUB hw).1 ⟨⟨n, T⟩, hT.1, rfl⟩⟩
  rw [sub_right_comm, sub_le_iff_le_add, sub_le_iff_le_add]
  refine (hr.auxiliarySupremum_le_objective hw hδ hT).trans ?_
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hr.perimeter_le_supPerimeter hw hM hT.1) hδ))
    (mul_le_mul_of_nonneg_left (hr.separatorSumSq_le_supSeparatorSumSq hw hM hT.1)
      (sq_nonneg δ))

theorem eventually_maximizer_distance_gt (hw : weakPrices.Nonempty) (hM : 3 ≤ M)
    (hξ : 0 < ξ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {n : ℕ} {T : AuxiliaryTest n}, T.Maximizes M B r₀ δ →
      max r₀ (auxiliarySupremum M B - ξ) < T.distance := by
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun δ : ℝ => auxiliarySupremum M B - δ * supPerimeter M B r₀ -
      δ ^ 2 * supSeparatorSumSq M B r₀) (𝓝[>] 0) (𝓝 (auxiliarySupremum M B)) := by
    simpa using ((tendsto_const_nhds (x := auxiliarySupremum M B)).sub
      (h0.mul_const (supPerimeter M B r₀))).sub ((h0.pow 2).mul_const (supSeparatorSumSq M B r₀))
  have hlt := max_lt hr.2 (sub_lt_self _ hξ)
  filter_upwards [eventually_mem_nhdsWithin, hlim.eventually_const_lt hlt] with δ hδ h
  intro n T hT
  exact h.trans_le (hr.maximizer_distance_bounds hw hM (le_of_lt hδ) hT).1

theorem exists_pos_forall_maximizers (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {T : AuxiliaryTest n}, T.Maximizes M B r₀ δ →
      max r₀ (auxiliarySupremum M B - ξ) < T.distance :=
  (eventually_mem_nhdsWithin.and (hr.eventually_maximizer_distance_gt hw hM hξ)).exists

theorem exists_maximizer_near_supremum (hw : weakPrices.Nonempty) (hM : 3 ≤ M)
    (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (n : ℕ) (T : AuxiliaryTest n),
      T.Maximizes M B r₀ δ ∧ 2 ≤ n + 1 ∧ max r₀ (auxiliarySupremum M B - ξ) < T.distance ∧
        ∀ᶠ p in 𝓝 T.develop, r₀ < T.boundary.terminalDistance p := by
  obtain ⟨δ, hδ, hall⟩ := hr.exists_pos_forall_maximizers hw hM hξ
  obtain ⟨n, T, hT⟩ := hr.exists_maximizer hw hM δ
  exact ⟨δ, hδ, n, T, hT, hr.two_le_cells hT.1, hall hT,
    T.eventually_lt_terminalDistance (max_lt_iff.mp (hall hT)).1⟩

end IsAuxiliaryThreshold

end DelaunayDirect.SaturatedPrice
