module

public import DelaunayDirect.DelaunayCompletion.ReducedPowers
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

namespace RationalElimination

variable {d : ℕ}

section Step

variable (A : Fin (d + 2) → Fin (d + 1) → ℚ)

def pivot : Fin (d + 2) :=
  (Fin.find? fun k => decide (A k 0 ≠ 0)).getD 0

theorem pivot_spec {k : Fin (d + 2)} (hk : A k 0 ≠ 0) :
    A (pivot A) 0 ≠ 0 ∧ pivot A ≤ k := by
  have h : ∃ i, A i 0 ≠ 0 := ⟨k, hk⟩
  rw [pivot, Fin.find?_decide_eq_dite, dite_eq_left h]
  exact ⟨Fin.find_spec h, Fin.find_le_of_pos h hk⟩

theorem pivot_zero_iff : A (pivot A) 0 = 0 ↔ ∀ k, A k 0 = 0 := by
  refine ⟨fun h k => ?_, fun h => h _⟩
  by_contra hk
  exact (pivot_spec A hk).1 h

def factor : Fin (d + 1) → ℚ :=
  let p := pivot A
  if A p 0 = 0 then 0 else fun i => A (p.succAbove i) 0 / A p 0

theorem factor_mul (i : Fin (d + 1)) :
    factor A i * A (pivot A) 0 = A ((pivot A).succAbove i) 0 := by
  dsimp only [factor]
  split
  next h => rw [h, mul_zero, (pivot_zero_iff A).mp h]
  next h => exact div_mul_cancel₀ _ h

def reduced : Fin (d + 1) → Fin d → ℚ :=
  let p := pivot A
  let t := factor A
  fun i j => A (p.succAbove i) j.succ - t i * A p j.succ

def restore (c : Fin (d + 1) → ℚ) : Fin (d + 2) → ℚ :=
  let t := factor A
  (pivot A).insertNth (-(∑ i, c i * t i)) c

theorem restore_succAbove (c : Fin (d + 1) → ℚ) (i : Fin (d + 1)) :
    restore A c ((pivot A).succAbove i) = c i :=
  Fin.insertNth_apply_succAbove ..

theorem sum_restore (c : Fin (d + 1) → ℚ) (j : Fin (d + 1)) :
    ∑ k, restore A c k * A k j =
      ∑ i, c i * (A ((pivot A).succAbove i) j - factor A i * A (pivot A) j) := by
  rw [Fin.sum_univ_succAbove _ (pivot A)]
  simp only [restore, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    neg_mul, Finset.sum_mul, neg_add_eq_sub, mul_sub, Finset.sum_sub_distrib, mul_assoc]

theorem restore_relation {c : Fin (d + 1) → ℚ} (hc : ∑ i, c i • reduced A i = 0) :
    ∑ k, restore A c k • A k = 0 := by
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  simp only [Pi.smul_apply, smul_eq_mul, sum_restore]
  cases j using Fin.cases with
  | zero => simp [factor_mul]
  | succ j =>
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, reduced]
      using congrFun hc j

theorem restore_leading {c : Fin (d + 1) → ℚ} {i : Fin (d + 1)}
    (hi : c i = 1) (ht : ∀ j, i < j → c j = 0) :
    restore A c ((pivot A).succAbove i) = 1 ∧
      ∀ k, (pivot A).succAbove i < k → restore A c k = 0 := by
  refine ⟨(restore_succAbove A c i).trans hi, ?_⟩
  intro k hk
  rcases (pivot A).eq_self_or_eq_succAbove k with rfl | ⟨j, rfl⟩
  · simp only [restore, Fin.insertNth_apply_same, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_ge i j with hij | hij
    · rw [ht j hij, zero_mul]
    · have hj := lt_of_le_of_lt (Fin.succAbove_le_succAbove_iff.mpr hij) hk
      have hz : A ((pivot A).succAbove j) 0 = 0 := by
        by_contra h
        exact hj.not_ge (pivot_spec A h).2
      simp [factor, ite_apply, hz]
  · rw [restore_succAbove, ht j (Fin.succAbove_lt_succAbove_iff.mp hk)]

end Step

def solve : {d : ℕ} → (Fin (d + 1) → Fin d → ℚ) → Vector ℚ (d + 1)
  | 0, _ => Vector.ofFn fun _ => 1
  | _ + 1, A =>
    let M := Vector.ofFn fun k => Vector.ofFn (A k)
    let B := fun k => (M.get k).get
    let c := solve (reduced B)
    Vector.ofFn (restore B c.get)

def relation (A : Fin (d + 1) → Fin d → ℚ) : Fin (d + 1) → ℚ :=
  (solve A).get

private theorem get_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) :
    (Vector.ofFn f).get = f := by
  funext i
  exact Vector.getElem_ofFn i.isLt

theorem relation_zero (A : Fin 1 → Fin 0 → ℚ) : relation A = fun _ => 1 := by
  rw [relation, solve, get_ofFn]

theorem relation_succ (A : Fin (d + 2) → Fin (d + 1) → ℚ) :
    relation A = restore A (relation (reduced A)) := by
  rw [relation, solve]
  simp only [get_ofFn, relation]

theorem relation_zero_row (A : Fin (d + 2) → Fin (d + 1) → ℚ) (h : ∀ k, A k 0 = 0) :
    relation A = Fin.cons 0 (relation (fun i j => A i.succ j.succ)) := by
  have hp : pivot A = 0 := by
    rw [pivot, Fin.find?_decide_eq_dite]
    simp [h]
  rw [relation_succ]
  simp [restore, reduced, factor, hp, h, Fin.insertNth_zero']

variable (A : Fin (d + 1) → Fin d → ℚ)

theorem relation_leading :
    ∃ i, relation A i = 1 ∧ ∀ j, i < j → relation A j = 0 := by
  induction d with
  | zero => exact ⟨0, congrFun (relation_zero A) 0, fun j h => by omega⟩
  | succ d ih =>
    obtain ⟨i, hi, ht⟩ := ih (reduced A)
    rw [relation_succ]
    exact ⟨_, restore_leading A hi ht⟩

theorem relation_ne_zero : relation A ≠ 0 := by
  obtain ⟨i, hi, _⟩ := relation_leading A
  exact fun h => one_ne_zero (hi.symm.trans (congrFun h i))

theorem sum_relation : ∑ k, relation A k • A k = 0 := by
  induction d with
  | zero => exact funext fun j => Fin.elim0 j
  | succ d ih =>
    rw [relation_succ]
    exact restore_relation A (ih (reduced A))

end RationalElimination

namespace ReducedPowers

open Polynomial

variable (p q : ℚ[X]) (op : Op)

def coefficients : Fin (p.natDegree * q.natDegree + 1) → ℚ :=
  RationalElimination.relation (columns p q op)

theorem coefficients_leading :
    ∃ i, coefficients p q op i = 1 ∧ ∀ j, i < j → coefficients p q op j = 0 :=
  RationalElimination.relation_leading (columns p q op)

theorem coefficients_ne_zero : coefficients p q op ≠ 0 :=
  RationalElimination.relation_ne_zero (columns p q op)

theorem sum_columns : ∑ k, coefficients p q op k • columns p q op k = 0 :=
  RationalElimination.sum_relation (columns p q op)

theorem sum_representatives :
    ∑ k, coefficients p q op k • representative p q op k.val = 0 := by
  funext ij
  simpa [columns, Finset.sum_apply] using congrFun (sum_columns p q op) (finProdFinEquiv ij)

end ReducedPowers

end DelaunayDirect.DelaunayCompletion
