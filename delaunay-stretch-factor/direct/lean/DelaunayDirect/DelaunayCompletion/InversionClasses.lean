module

public import DelaunayDirect.DelaunayCompletion.CapDrops
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Setoid.Basic

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open CapFamily Real

namespace Inversion

variable {M t : ℕ} {β : ℤ → ℝ} {r s u v d : ℤ}

theorem drop_add_mul (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π) (r s q : ℤ) :
    β (r + q * M) - β (s + q * M) = β r - β s := by
  have hp : Function.Periodic (fun k : ℤ => β (r + k) - β (s + k)) (M : ℤ) := by
    intro k
    dsimp only
    rw [← add_assoc, ← add_assoc, turn, turn, add_sub_add_right_eq_sub]
  simpa using hp.int_mul_eq q

theorem add_mul_iff (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π) (r s q : ℤ) :
    Inversion β (r + q * M) (s + q * M) ↔ Inversion β r s := by
  rw [Inversion, Inversion, add_lt_add_iff_right]
  apply and_congr_right'
  rw [← sub_pos, drop_add_mul turn, sub_pos]

def rep (M : ℕ) (p : ℤ × ℤ) : ℕ × ℤ := (slotResidue M p.1, p.2 - p.1)

theorem rep_add_mul (M : ℕ) (r s q : ℤ) :
    rep M (r + q * M, s + q * M) = rep M (r, s) := by
  simp only [rep, slotResidue_add_mul, add_sub_add_right_eq_sub]

theorem rep_of_lt (ht : t < M) (d : ℤ) :
    rep M (t, (t : ℤ) + d) = (t, d) := by
  simp only [rep, slotResidue_natCast ht, add_sub_cancel_left]

theorem rep_eq_iff (hM : 0 < M) :
    rep M (r, s) = rep M (u, v) ↔
      ∃ q : ℤ, u = r + q * M ∧ v = s + q * M := by
  constructor
  · intro he
    simp only [rep, Prod.mk.injEq] at he
    obtain ⟨ht, hd⟩ := he
    have hr := slotResidue_add_div_mul hM r
    have hu := slotResidue_add_div_mul hM u
    rw [← ht] at hu
    refine ⟨u / M - r / M, ?_⟩
    rw [sub_mul]
    omega
  · rintro ⟨q, rfl, rfl⟩
    exact (rep_add_mul M r s q).symm

theorem drop_eq_of_rep_eq (hM : 0 < M) (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π)
    (he : rep M (r, s) = rep M (u, v)) :
    β r - β s = β u - β v := by
  obtain ⟨q, rfl, rfl⟩ := (rep_eq_iff hM).mp he
  exact (drop_add_mul turn r s q).symm

def pairs (β : ℤ → ℝ) : Set (ℤ × ℤ) := {p | Inversion β p.1 p.2}

def classes (M : ℕ) (β : ℤ → ℝ) : Set (ℕ × ℤ) := rep M '' pairs β

def translation (M : ℕ) (β : ℤ → ℝ) : Setoid (pairs β) :=
  Setoid.ker ((pairs β).domRestrict (rep M))

theorem translation_iff (hM : 0 < M) (p p' : pairs β) :
    translation M β p p' ↔
      ∃ q : ℤ, p'.1.1 = p.1.1 + q * M ∧ p'.1.2 = p.1.2 + q * M :=
  rep_eq_iff hM

def quotientEquivClasses (M : ℕ) (β : ℤ → ℝ) :
    Quotient (translation M β) ≃ classes M β :=
  (Setoid.quotientKerEquivRange ((pairs β).domRestrict (rep M))).trans
    (Set.equivOfEq (Set.range_domRestrict _ _))

theorem rep_mem_classes (M : ℕ) (hi : Inversion β r s) : rep M (r, s) ∈ classes M β :=
  ⟨(r, s), hi, rfl⟩

variable (hM : 0 < M) (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π)
include hM turn

theorem rep_mem_classes_iff (r s : ℤ) :
    rep M (r, s) ∈ classes M β ↔ Inversion β r s := by
  refine ⟨?_, rep_mem_classes M⟩
  rintro ⟨⟨u, v⟩, hi, he⟩
  obtain ⟨q, rfl, rfl⟩ := (rep_eq_iff hM).mp he
  exact (add_mul_iff turn u v q).mpr hi

theorem mem_classes_iff :
    (t, d) ∈ classes M β ↔ t < M ∧ Inversion β t ((t : ℤ) + d) := by
  constructor
  · rintro ⟨⟨r, s⟩, hi, he⟩
    have ht : t < M := (congrArg Prod.fst he.symm).trans_lt (slotResidue_lt hM r)
    refine ⟨ht, (rep_mem_classes_iff hM turn _ _).mp ?_⟩
    rw [rep_of_lt ht]
    exact ⟨(r, s), hi, he⟩
  · rintro ⟨ht, hi⟩
    exact ⟨(t, (t : ℤ) + d), hi, rep_of_lt ht d⟩

open scoped Classical in
def shortClasses (M : ℕ) (β : ℤ → ℝ) : Finset (ℕ × ℤ) :=
  ((Finset.range M) ×ˢ (Finset.Ioo (0 : ℤ) M)).filter fun p =>
    Inversion β p.1 ((p.1 : ℤ) + p.2)

omit hM turn in
theorem mem_shortClasses :
    (t, d) ∈ shortClasses M β ↔
      t < M ∧ d ∈ Set.Ioo (0 : ℤ) M ∧ Inversion β t ((t : ℤ) + d) := by
  simp only [shortClasses, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Ioo, Set.mem_Ioo, and_assoc]

theorem rep_mem_shortClasses_iff (r s : ℤ) :
    rep M (r, s) ∈ shortClasses M β ↔
      Inversion β r s ∧ s - r ∈ Set.Ioo (0 : ℤ) M := by
  rw [← rep_mem_classes_iff hM turn r s]
  simp only [rep, mem_shortClasses, mem_classes_iff hM turn, and_comm, and_left_comm]

theorem image_short_pairs :
    rep M '' {p ∈ pairs β | p.2 - p.1 ∈ Set.Ioo (0 : ℤ) M} =
      (shortClasses M β : Set (ℕ × ℤ)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨r, s⟩, hp, rfl⟩
    exact (rep_mem_shortClasses_iff hM turn r s).mpr hp
  · rintro ⟨t, d⟩ hp
    obtain ⟨ht, hd, hi⟩ := mem_shortClasses.mp hp
    refine ⟨(t, (t : ℤ) + d), ⟨hi, ?_⟩, rep_of_lt ht d⟩
    simpa only [add_sub_cancel_left] using hd

theorem classes_eq_shortClasses
    (hgap : ∀ r s, Inversion β r s → s - r ∈ Set.Ioo (0 : ℤ) M) :
    classes M β = (shortClasses M β : Set (ℕ × ℤ)) := by
  rw [← image_short_pairs hM turn, Set.sep_eq_self_iff_mem_true.mpr (fun _ hp => hgap _ _ hp)]
  rfl

omit hM turn in
theorem card_shortClasses_le (M : ℕ) (β : ℤ → ℝ) :
    (shortClasses M β).card ≤ M * (M - 1) := by
  classical
  unfold shortClasses
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Finset.card_range, Int.card_Ioo]
  congr 1
  omega

end Inversion

namespace CapBoundary.Admissible

open Inversion

variable {b : ℕ} {D : CapBoundary b} {h : ℝ} {m : ℤ → ℕ} {φ : ℤ → ℝ}
  (ha : D.Admissible h m φ)
include ha

theorem initial_inversion_classes :
    let M := start m b
    let β := initialArg b m D.α φ
    classes M β = (shortClasses M β : Set (ℕ × ℤ)) :=
  classes_eq_shortClasses ha.step_period_pos (initialArg_turn D.α φ ha.step_period_pos)
    fun _ _ hi => (ha.initial_inversion_bounds hi).1

theorem initial_inversion_count :
    let M := start m b
    let β := initialArg b m D.α φ
    (classes M β).Finite ∧ (classes M β).ncard ≤ M * (M - 1) := by
  intro M β
  rw [ha.initial_inversion_classes, Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _, card_shortClasses_le M β⟩

theorem initial_inversion_quotient :
    let M := start m b
    let β := initialArg b m D.α φ
    Finite (Quotient (translation M β)) ∧
      Nat.card (Quotient (translation M β)) = (shortClasses M β).card := by
  intro M β
  have e := quotientEquivClasses M β
  refine ⟨e.finite_iff.mpr (Set.finite_coe_iff.mpr ha.initial_inversion_count.1), ?_⟩
  rw [Nat.card_congr e, Nat.card_coe_set_eq, ha.initial_inversion_classes, Set.ncard_coe_finset]

end CapBoundary.Admissible
end DelaunayDirect.DelaunayCompletion
