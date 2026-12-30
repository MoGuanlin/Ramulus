module

public import DelaunayStretch.Shape.BudgetLimits

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder

variable {m n r : ℕ}

namespace WeakChain

theorem mark_counts_le_of_injective {marks : Finset (Fin (n + 1))}
    {kept : Finset (Fin (r + 1))} {f : Fin (r + 1) → Fin (n + 1)}
    (hf : Function.Injective f) (hmem : ∀ i, f i ∈ marks ↔ i ∈ kept) :
    keptᶜ.card ≤ marksᶜ.card ∧ kept.card ≤ marks.card := by
  constructor
  · refine Finset.card_le_card_of_injOn f ?_ hf.injOn
    intro i hi
    exact Finset.mem_compl.mpr (mt (hmem i).mp (Finset.mem_compl.mp hi))
  · exact Finset.card_le_card_of_injOn f (fun i hi => (hmem i).mpr hi) hf.injOn

section Merge

variable (j : Fin (n + 1)) (marks : Finset (Fin (n + 2)))

def mergeMarks : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => j.succ.succAbove i ∈ marks ∧ j.castSucc.succAbove i ∈ marks

theorem mem_mergeMarks (i : Fin (n + 1)) :
    i ∈ mergeMarks j marks ↔ j.succ.succAbove i ∈ marks ∧ j.castSucc.succAbove i ∈ marks := by
  simp only [mergeMarks, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_mergeMarks_self :
    j ∈ mergeMarks j marks ↔ j.castSucc ∈ marks ∧ j.succ ∈ marks := by
  rw [mem_mergeMarks, Fin.succAbove_succ_self, Fin.succAbove_castSucc_self]

theorem mem_mergeMarks_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    i ∈ mergeMarks j marks ↔ j.succ.succAbove i ∈ marks := by
  rw [mem_mergeMarks, succAbove_castSucc_eq_succAbove_succ hi, and_self]

def mergeBudgetIdx : Fin (n + 1) → Fin (n + 2) :=
  if j.castSucc ∈ marks then j.castSucc.succAbove else j.succ.succAbove

theorem strictMono_mergeBudgetIdx : StrictMono (mergeBudgetIdx j marks) := by
  unfold mergeBudgetIdx
  split <;> exact Fin.strictMono_succAbove _

theorem mergeBudgetIdx_mem_iff (i : Fin (n + 1)) :
    mergeBudgetIdx j marks i ∈ marks ↔ i ∈ mergeMarks j marks := by
  by_cases hi : i = j
  · rw [hi, mem_mergeMarks_self, mergeBudgetIdx]
    split <;> simp_all
  · rw [mem_mergeMarks_of_ne j marks hi, mergeBudgetIdx]
    split
    · rw [succAbove_castSucc_eq_succAbove_succ hi]
    · rfl

theorem mergeMarks_counts_le :
    (mergeMarks j marks)ᶜ.card ≤ marksᶜ.card ∧ (mergeMarks j marks).card ≤ marks.card :=
  mark_counts_le_of_injective (strictMono_mergeBudgetIdx j marks).injective
    (mergeBudgetIdx_mem_iff j marks)

variable (W : WeakChain (n + 1)) (he : W.disk j.castSucc = W.disk j.succ)

theorem merge_formalChord (l : Fin (n + 2)) :
    formalChord (W.merge j he).pos l = formalChord W.pos (skipLevel j l) := by
  simp only [formalChord, merge_pos, skipGate_tag]

theorem merge_eligible (i : Fin (n + 1)) (hl : W.Eligible (j.succ.succAbove i))
    (hr : W.Eligible (j.castSucc.succAbove i)) : (W.merge j he).Eligible i := by
  refine ⟨fun hi => hl.1 (by rw [hi, Fin.succ_succAbove_zero]),
    fun hi => hr.2.1 (by rw [hi, Fin.succAbove_ne_last_last j.castSucc_ne_last]), ?_⟩
  rw [merge_formalChord, merge_formalChord, skipLevel_castSucc, skipLevel_succ]
  by_cases hi : i = j
  · subst i
    rw [Fin.succAbove_succ_self] at hl
    rw [Fin.succAbove_castSucc_self] at hr
    rw [Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, hl.2.2, ← hr.2.2,
      Fin.castSucc_succ]
  · rw [succAbove_castSucc_eq_succAbove_succ hi]
    exact hl.2.2

theorem Admissible.merge {W : WeakChain (n + 1)} {marks : Finset (Fin (n + 2))}
    (ha : W.Admissible m marks) (j : Fin (n + 1)) (he : W.disk j.castSucc = W.disk j.succ) :
    (W.merge j he).Admissible m (mergeMarks j marks) := by
  obtain ⟨ho, hm⟩ := mergeMarks_counts_le j marks
  refine ⟨?_, ho.trans ha.ordinary, hm.trans ha.marked⟩
  intro i hi
  obtain ⟨hl, hr⟩ := (mem_mergeMarks j marks i).mp hi
  exact W.merge_eligible j he i (ha.eligible _ hl) (ha.eligible _ hr)

theorem merge_all_marked_iff (D : Disk) :
    (∀ i, (W.merge j he).disk i = D → i ∈ mergeMarks j marks) ↔
      ∀ k, W.disk k = D → k ∈ marks := by
  constructor
  · intro hall k hk
    by_cases h : k = j.succ
    · subst k
      have hj := hall j (by rw [merge_disk, Fin.succAbove_succ_self, he, hk])
      exact ((mem_mergeMarks_self j marks).mp hj).2
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
    exact ((mem_mergeMarks j marks i).mp (hall i hk)).1
  · intro hall i hi
    rw [merge_disk] at hi
    exact (mem_mergeMarks j marks i).mpr
      ⟨hall _ hi, hall _ ((W.disk_eq_at_skip j he i).symm.trans hi)⟩

end Merge

variable {W : WeakChain n} {V : WeakChain r} {marks : Finset (Fin (n + 1))}

theorem MergesTo.exists_admissible (h : W.MergesTo V) (ha : W.Admissible m marks) :
    ∃ kept, V.Admissible m kept ∧ keptᶜ.card ≤ marksᶜ.card ∧ kept.card ≤ marks.card ∧
      ∀ D, (∀ i, V.disk i = D → i ∈ kept) ↔ ∀ k, W.disk k = D → k ∈ marks := by
  induction h with
  | refl => exact ⟨marks, ha, le_rfl, le_rfl, fun _ => Iff.rfl⟩
  | @step n r W V j he _ ih =>
    obtain ⟨kept, hV, ho, hm, hall⟩ := ih (ha.merge j he)
    obtain ⟨ho', hm'⟩ := mergeMarks_counts_le j marks
    exact ⟨kept, hV, ho.trans ho', hm.trans hm',
      fun D => (hall D).trans (W.merge_all_marked_iff j marks he D)⟩

end WeakChain

end DelaunayStretch.DiskChain
