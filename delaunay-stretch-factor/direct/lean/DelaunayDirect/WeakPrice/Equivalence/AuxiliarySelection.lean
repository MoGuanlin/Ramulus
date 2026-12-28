module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryBoundaryOrientation
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunMaximizer
import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set

variable {n M B j : ℕ} {r₀ δ ξ d : ℝ}

namespace AuxiliaryTest

structure SelectionProperties (T : AuxiliaryTest n) (M : ℕ) : Prop where
  runSpacing : T.RunSpacing M
  separatorsTight : T.SeparatorsTight
  outerPathsShortest : T.OuterPathsShortest

theorem Maximizes.selectionProperties [NeZero n] {T : AuxiliaryTest n}
    (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ) (hd : r₀ < T.distance) :
    T.SelectionProperties M :=
  ⟨hT.runSpacing hδ, hT.separatorsTight hδ hd, hT.outerPathsShortest hδ hd⟩

end AuxiliaryTest

def eligibleDistances (M B : ℕ) : Set ℝ :=
  {d | ∃ (n : ℕ) (T : AuxiliaryTest n),
    T.boundary.charge M ≤ B ∧ T.SelectionProperties M ∧ T.distance = d}

theorem AuxiliaryTest.SelectionProperties.distance_mem {T : AuxiliaryTest n}
    (hT : T.SelectionProperties M) (hc : T.boundary.charge M ≤ B) :
    T.distance ∈ eligibleDistances M B :=
  ⟨n, T, hc, hT, rfl⟩

namespace IsAuxiliaryThreshold

variable (hr : IsAuxiliaryThreshold M B r₀)
include hr

theorem exists_selected_maximizer (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (n : ℕ) (T : AuxiliaryTest n),
      T.Maximizes M B r₀ δ ∧ 2 ≤ n + 1 ∧
      T.boundary.charge M = leastBudget M B ∧ T.boundary.charge M ≤ B ∧
      max r₀ (auxiliarySupremum M B - ξ) < T.distance ∧
      T.distance ≤ auxiliarySupremum M B ∧ T.distance ≤ sInf weakPrices ∧
      T.SelectionProperties M := by
  obtain ⟨δ, hδ, n, T, hT, hn, hmax, _⟩ := hr.exists_maximizer_near_supremum hw hM hξ
  have : NeZero n := NeZero.of_pos (Nat.le_of_succ_le_succ hn)
  have hc := hr.charge_eq hw hT.1
  have hd := (hr.maximizer_distance_bounds hw hM hδ.le hT).2
  exact ⟨δ, hδ, n, T, hT, hn, hc, hc.trans_le (leastBudget_le M B), hmax, hd,
    hd.trans (auxiliarySupremum_le_sInf_weakPrices hw M B),
    hT.selectionProperties hδ (max_lt_iff.mp hmax).1⟩

end IsAuxiliaryThreshold

def selectionDistances (j M : ℕ) : Set ℝ :=
  eligibleDistances M (initialBudget j M)

variable {W : ℕ → ℝ} {scores : ℕ → Set ℝ}
  (hW : ∀ j ≥ 32, W j = sSup (insert 1 (scores j)))
  (hlift : ∀ j ≥ 32, HasScoreLifts j (scores j))
  (hw : weakPrices.Nonempty) (hlower : 1.59349860184618 < sInf weakPrices)
  (hbracket : ∀ j ≥ 32, sInf weakPrices ≤ W j + 3 * (1 / 2 : ℝ) ^ j)

include hW hlift hw hlower hbracket

theorem exists_auxiliary_selection (hj : 32 ≤ j) (hM : 3 ≤ M) (hξ : 0 < ξ) :
    ∃ (n : ℕ) (T : AuxiliaryTest n), 2 ≤ n + 1 ∧
      T.boundary.charge M = leastBudget M (initialBudget j M) ∧
      T.boundary.charge M ≤ initialBudget j M ∧
      W j - ξ < T.distance ∧ T.distance ≤ sInf weakPrices ∧ T.SelectionProperties M := by
  obtain ⟨hπ, hjW, hWP⟩ := auxiliarySupremum_threshold hW hlift hw hlower hbracket hj M
  obtain ⟨r₀, hr⟩ := exists_auxiliaryThreshold hw ((hπ.trans hjW).trans_le hWP)
  obtain ⟨_, _, n, T, _, hn, hc, hb, hmax, _, hd, hp⟩ :=
    hr.exists_selected_maximizer hw hM hξ
  exact ⟨n, T, hn, hc, hb, (sub_le_sub hWP le_rfl).trans_lt (max_lt_iff.mp hmax).2, hd, hp⟩

theorem auxiliarySelection : Selection (sInf weakPrices) W selectionDistances := by
  intro j hj M hM ξ hξ
  obtain ⟨_, T, _, _, hb, hlo, hhi, hp⟩ :=
    exists_auxiliary_selection hW hlift hw hlower hbracket hj hM hξ
  exact ⟨T.distance, hp.distance_mem hb, hlo, hhi⟩

end DelaunayDirect.SaturatedPrice
