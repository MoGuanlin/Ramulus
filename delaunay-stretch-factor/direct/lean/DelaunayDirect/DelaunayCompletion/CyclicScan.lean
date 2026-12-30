module

public import DelaunayDirect.DelaunayCompletion.ExchangeClasses
public import Mathlib.Data.List.Find
public import Mathlib.Order.SuccPred.Archimedean

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open CapFamily Real

variable {M r : ℕ} {β : ℤ → ℝ} {u v : ℤ}

namespace Inversion

theorem adjacent_iff (k : ℤ) : Inversion β k (k + 1) ↔ β (k + 1) < β k :=
  and_iff_right (by omega : k < k + 1)

theorem exists_adjacent (hi : Inversion β u v) :
    ∃ k ∈ Set.Ico u v, Inversion β k (k + 1) := by
  by_contra h
  have hm : MonotoneOn β (Set.Icc u v) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Icc
    intro k _ hk hs
    rw [Order.succ_eq_add_one] at hs ⊢
    exact le_of_not_gt fun hd =>
      h ⟨k, ⟨hk.1, Int.add_one_le_iff.mp hs.2⟩, (adjacent_iff k).mpr hd⟩
  exact hi.2.not_ge (hm (Set.left_mem_Icc.mpr hi.1.le) (Set.right_mem_Icc.mpr hi.1.le) hi.1.le)

theorem classes_eq_empty_iff (M : ℕ) : classes M β = ∅ ↔ Monotone β := by
  rw [classes, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem, monotone_iff_forall_lt]
  simp only [Prod.forall, pairs, Set.mem_ofPred_eq, Inversion, not_and, not_lt]

variable (hM : 0 < M) (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π)
include hM turn

theorem adjacent_drop_residue (k : ℤ) :
    β k - β (k + 1) = β (slotResidue M k) - β ((slotResidue M k : ℤ) + 1) := by
  have hd := drop_add_mul turn (slotResidue M k) ((slotResidue M k : ℤ) + 1) (k / M)
  rwa [add_right_comm (slotResidue M k : ℤ) 1, slotResidue_add_div_mul hM] at hd

theorem adjacent_residue_iff (k : ℤ) :
    Inversion β k (k + 1) ↔ Inversion β (slotResidue M k) ((slotResidue M k : ℤ) + 1) := by
  rw [adjacent_iff, adjacent_iff, ← sub_pos, adjacent_drop_residue hM turn, sub_pos]

theorem exists_adjacent_in_period (hi : Inversion β u v) :
    ∃ t : ℕ, t < M ∧ Inversion β t ((t : ℤ) + 1) := by
  obtain ⟨k, _, hk⟩ := hi.exists_adjacent
  exact ⟨_, slotResidue_lt hM k, (adjacent_residue_iff hM turn k).mp hk⟩

end Inversion

open Inversion

noncomputable def cyclicScan (M : ℕ) (β : ℤ → ℝ) : Option ℕ :=
  (List.range M).find? fun t => decide (β ((t : ℤ) + 1) < β t)

theorem cyclicScan_eq_find? {test : ℕ → Bool}
    (htest : ∀ t < M, test t = true ↔ β ((t : ℤ) + 1) < β t) :
    cyclicScan M β = (List.range M).find? test := by
  apply List.find?_congr rfl
  intro t ht
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact (htest t (List.mem_range.mp ht)).symm

theorem cyclicScan_eq_some_iff :
    cyclicScan M β = some r ↔ r < M ∧ Inversion β r ((r : ℤ) + 1) ∧
      ∀ j : ℕ, j < r → β j ≤ β ((j : ℤ) + 1) := by
  rw [cyclicScan, List.find?_eq_some_iff_getElem, adjacent_iff]
  simp only [List.getElem_range, List.length_range, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, exists_prop, exists_eq_left, and_left_comm]

theorem cyclicScan_eq_none_iff :
    cyclicScan M β = none ↔ ∀ t : ℕ, t < M → β t ≤ β ((t : ℤ) + 1) := by
  simp only [cyclicScan, List.find?_eq_none, List.mem_range, decide_eq_true_eq, not_lt]

section Turn

variable (hM : 0 < M) (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π)
include hM turn

theorem cyclicScan_eq_last_iff :
    cyclicScan M β = some (M - 1) ↔ β 0 + 2 * π < β ((M : ℤ) - 1) ∧
      ∀ j : ℕ, j < M - 1 → β j ≤ β ((j : ℤ) + 1) := by
  have hs : β M = β 0 + 2 * π := by simpa using turn 0
  rw [cyclicScan_eq_some_iff, and_iff_right (by omega : M - 1 < M), adjacent_iff,
    Nat.cast_sub hM, Nat.cast_one, sub_add_cancel, hs]

theorem cyclicScan_ne_of_tie {k : ℤ} (htie : β k = β (k + 1)) :
    cyclicScan M β ≠ some (slotResidue M k) := by
  intro h
  have hi := (adjacent_residue_iff hM turn k).mpr (cyclicScan_eq_some_iff.mp h).2.1
  exact hi.2.ne htie.symm

theorem cyclicScan_eq_some_iff_isLeast :
    cyclicScan M β = some r ↔ IsLeast {t : ℕ | (t, (1 : ℤ)) ∈ classes M β} r := by
  rw [cyclicScan_eq_some_iff]
  constructor
  · rintro ⟨hr, hi, hprev⟩
    refine ⟨(mem_classes_iff hM turn).mpr ⟨hr, hi⟩, ?_⟩
    intro t ht
    exact le_of_not_gt fun hlt => ((mem_classes_iff hM turn).mp ht).2.2.not_ge (hprev t hlt)
  · rintro ⟨hmem, hmin⟩
    obtain ⟨hr, hi⟩ := (mem_classes_iff hM turn).mp hmem
    refine ⟨hr, hi, fun j hj => le_of_not_gt fun hd => ?_⟩
    exact hj.not_ge (hmin ((mem_classes_iff hM turn).mpr ⟨hj.trans hr, (adjacent_iff _).mpr hd⟩))

theorem cyclicScan_eq_none_iff_monotone : cyclicScan M β = none ↔ Monotone β := by
  rw [cyclicScan_eq_none_iff, monotone_iff_forall_lt]
  constructor
  · intro hn u v huv
    apply le_of_not_gt
    intro hd
    obtain ⟨t, ht, hi⟩ := exists_adjacent_in_period hM turn (u := u) (v := v) ⟨huv, hd⟩
    exact hi.2.not_ge (hn t ht)
  · exact fun hm _ _ => hm (by omega)

theorem cyclicScan_eq_none_iff_classes : cyclicScan M β = none ↔ classes M β = ∅ :=
  (cyclicScan_eq_none_iff_monotone hM turn).trans (classes_eq_empty_iff M).symm

theorem Inversion.exists_first_descent (hi : Inversion β u v) :
    ∃ r, cyclicScan M β = some r ∧ IsLeast {t : ℕ | (t, (1 : ℤ)) ∈ classes M β} r := by
  have hn : cyclicScan M β ≠ none :=
    fun h => hi.2.not_ge ((cyclicScan_eq_none_iff_monotone hM turn).mp h hi.1.le)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hn)
  exact ⟨r, hr, (cyclicScan_eq_some_iff_isLeast hM turn).mp hr⟩

end Turn

namespace SortingInvariant

open PeriodicSwap

variable (hs : SortingInvariant M β)
include hs

theorem scan_none_iff : cyclicScan M β = none ↔ (classes M β).ncard = 0 := by
  rw [Set.ncard_eq_zero hs.finite]
  exact cyclicScan_eq_none_iff_classes (lt_of_lt_of_le (by decide) hs.two_le) hs.turn

theorem scan_some_iff : (∃ t, cyclicScan M β = some t) ↔ 0 < (classes M β).ncard := by
  rw [← Option.isSome_iff_exists, Option.isSome_iff_ne_none, Ne, hs.scan_none_iff,
    Nat.pos_iff_ne_zero]

theorem scan_step (h : cyclicScan M β = some r) :
    let β' := exchange M r β
    β r - β ((r : ℤ) + 1) ∈ Set.Ioo 0 (π / 2) ∧ SortingInvariant M β' ∧
      (classes M β').ncard + 1 = (classes M β).ncard :=
  hs.step (cyclicScan_eq_some_iff.mp h).2.1

end SortingInvariant
end DelaunayDirect.DelaunayCompletion
