module

public import DelaunayStretch.UpperBound.SignedCircleCosts.DiskCosts
public import DelaunayStretch.UpperBound.SignedCircleCosts.MidpointProjection
public import Mathlib.Order.SuccPred.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Finset

variable {n : ℕ} {A : DiskChain n} {R : ODERootData} {j k : Fin (n + 2)}

private theorem sum_le_of_price_steps (p : Fin (n + 2) → ℝ) (t : Fin (n + 1))
    (hjk : j ≤ k) {e : Fin (n + 1) → ℝ}
    (step : ∀ i : Fin (n + 1), j < i.succ ∧ i.castSucc < k →
      e i ≤ p i.succ - p i.castSucc ∧ (i = t → e i < p i.succ - p i.castSucc)) :
    (∑ i : Fin (n + 1) with j < i.succ ∧ i.castSucc < k, e i) ≤ p k - p j ∧
    (j < t.succ ∧ t.castSucc < k →
      (∑ i : Fin (n + 1) with j < i.succ ∧ i.castSucc < k, e i) < p k - p j) := by
  rw [← sum_level_differences p hjk]
  have hle (i : Fin (n + 1)) (hi : i ∈ univ.filter fun i => j < i.succ ∧ i.castSucc < k) :
      e i ≤ p i.succ - p i.castSucc := (step i (mem_filter.mp hi).2).1
  exact ⟨sum_le_sum hle, fun ht => sum_lt_sum hle
    ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩, (step t ht).2 rfl⟩⟩

variable (C : UpperNumericCertificate R) (hend : A.d (Fin.last (n + 1)) = 0)
include C hend

theorem left_block_sum (hjk : j ≤ k)
    (hs : ∀ i : Fin (n + 1), j < i.succ ∧ i.castSucc < k → SaturatedGates A i)
    (hl : ∀ i : Fin (n + 1), j < i.succ ∧ i.castSucc < k → LeftWingDisk A i) :
    let p := fun l => levelPrice R A l (-levelSign A l)
    (∑ i : Fin (n + 1) with j < i.succ ∧ i.castSucc < k, diskExcess R A i) ≤ p k - p j ∧
    (j = 0 → j < k →
      (∑ i : Fin (n + 1) with j < i.succ ∧ i.castSucc < k, diskExcess R A i) < p k - p j) := by
  have h := sum_le_of_price_steps (fun l => levelPrice R A l (-levelSign A l)) 0 hjk
    (e := diskExcess R A) (by
      intro i hi
      obtain ⟨hle, hlt⟩ := (hs i hi).left_wing_cost C hend (hl i hi)
      refine ⟨hle, ?_⟩
      rintro rfl
      simpa using hlt rfl)
  refine ⟨h.1, ?_⟩
  rintro rfl hk
  exact h.2 ⟨Fin.succ_pos _, hk⟩

theorem right_block_sum (hjk : j ≤ k)
    (hs : ∀ i : Fin (n + 1), j < i.succ ∧ i.castSucc < k → SaturatedGates A i)
    (hr : ∀ i : Fin (n + 1), j < i.succ ∧ i.castSucc < k → RightWingDisk A i) :
    let p := fun l => levelPrice R A l (levelSign A l)
    (∑ i : Fin (n + 1) with j < i.succ ∧ i.castSucc < k, diskExcess R A i) ≤ p j - p k ∧
    (k = Fin.last (n + 1) → j < k →
      (∑ i : Fin (n + 1) with j < i.succ ∧ i.castSucc < k, diskExcess R A i) < p j - p k) := by
  have h := sum_le_of_price_steps (fun l => -levelPrice R A l (levelSign A l)) (Fin.last n) hjk
    (e := diskExcess R A) (by
      intro i hi
      obtain ⟨hle, hlt⟩ := (hs i hi).right_wing_cost C hend (hr i hi)
      rw [neg_sub_neg]
      refine ⟨hle, ?_⟩
      rintro rfl
      simpa using hlt rfl)
  simp only [neg_sub_neg] at h
  refine ⟨h.1, ?_⟩
  rintro rfl hj
  exact h.2 ⟨hj, Fin.castSucc_lt_last _⟩

theorem left_wing_sum_of_saturated (j : Fin (n + 2))
    (hs : ∀ i : Fin (n + 1), i.castSucc < j → SaturatedGates A i)
    (hl : ∀ i : Fin (n + 1), i.castSucc < j → LeftWingDisk A i) :
    (∑ i : Fin (n + 1) with i.castSucc < j, diskExcess R A i) ≤
      levelPrice R A j (-levelSign A j) ∧
    ((∑ i : Fin (n + 1) with i.castSucc < j, diskExcess R A i) <
      levelPrice R A j (-levelSign A j) ↔ 0 < j) := by
  obtain ⟨hle, hlt⟩ := left_block_sum C hend (Fin.zero_le j)
    (fun i hi => hs i hi.2) (fun i hi => hl i hi.2)
  specialize hlt rfl
  simp only [Fin.succ_pos, true_and, levelPrice_zero, sub_zero] at hle hlt
  refine ⟨hle, ⟨fun ht => (Fin.zero_le j).lt_of_ne ?_, hlt⟩⟩
  rintro rfl
  simp at ht

theorem right_wing_sum_of_saturated (j : Fin (n + 2))
    (hs : ∀ i : Fin (n + 1), j < i.succ → SaturatedGates A i)
    (hr : ∀ i : Fin (n + 1), j < i.succ → RightWingDisk A i) :
    (∑ i : Fin (n + 1) with j < i.succ, diskExcess R A i) ≤
      levelPrice R A j (levelSign A j) ∧
    ((∑ i : Fin (n + 1) with j < i.succ, diskExcess R A i) <
      levelPrice R A j (levelSign A j) ↔ j < Fin.last (n + 1)) := by
  obtain ⟨hle, hlt⟩ := right_block_sum C hend (Fin.le_last j)
    (fun i hi => hs i hi.1) (fun i hi => hr i hi.1)
  specialize hlt rfl
  simp only [Fin.castSucc_lt_last, and_true, levelPrice_last, sub_zero] at hle hlt
  refine ⟨hle, ⟨fun ht => (Fin.le_last j).lt_of_ne ?_, hlt⟩⟩
  rintro rfl
  simp [fun i : Fin (n + 1) => (Fin.le_last i.succ).not_gt] at ht

end DelaunayStretch.SignedCircleCosts
