module

public import DelaunayStretch.Criticality.WeakChain

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder

variable {n : ℕ}

namespace Ladder

variable (j : Fin (n + 1))

def skipLevel : Fin (n + 2) → Fin (n + 3) := j.castSucc.succ.succAbove

theorem strictMono_skipLevel : StrictMono (skipLevel j) := Fin.strictMono_succAbove _

@[simp] theorem skipLevel_zero : skipLevel j 0 = 0 := Fin.succ_succAbove_zero _

@[simp] theorem skipLevel_last :
    skipLevel j (Fin.last (n + 1)) = Fin.last (n + 2) := by
  rw [skipLevel, Fin.succ_castSucc, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]

@[simp] theorem skipLevel_gate (k : Fin n) :
    skipLevel j k.castSucc.succ = (j.succAbove k).castSucc.succ := by
  rw [skipLevel, Fin.succ_succAbove_succ, Fin.castSucc_succAbove_castSucc]

theorem skipLevel_castSucc (i : Fin (n + 1)) :
    skipLevel j i.castSucc = (j.succ.succAbove i).castSucc := by
  rw [skipLevel, Fin.succ_castSucc, Fin.castSucc_succAbove_castSucc]

theorem skipLevel_succ (i : Fin (n + 1)) :
    skipLevel j i.succ = (j.castSucc.succAbove i).succ :=
  Fin.succ_succAbove_succ _ _

theorem succAbove_castSucc_eq_succAbove_succ {i j : Fin (n + 1)} (hi : i ≠ j) :
    j.castSucc.succAbove i = j.succ.succAbove i := by
  rcases lt_or_gt_of_ne hi with h | h
  · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_succ_of_le _ _ h.le]
  · rw [Fin.succAbove_castSucc_of_le _ _ h.le, Fin.succAbove_succ_of_lt _ _ h]

def skipGate : Tag n → Tag (n + 1)
  | .source => .source
  | .gate k s => .gate (j.succAbove k) s
  | .sink => .sink

@[simp] theorem skipGate_source : skipGate j .source = .source := rfl
@[simp] theorem skipGate_sink : skipGate j .sink = .sink := rfl

@[simp] theorem skipGate_gate (k : Fin n) (s : Side) :
    skipGate j (.gate k s) = .gate (j.succAbove k) s := rfl

theorem skipGate_injective : Function.Injective (skipGate j) := by
  intro a b
  cases a <;> cases b <;> simp [skipGate]

@[simp] theorem skipGate_tag (k : Fin (n + 2)) (s : Side) :
    skipGate j (tag k s) = tag (skipLevel j k) s := by
  cases k using Fin.cases with
  | zero => rw [skipLevel_zero, tag_zero, tag_zero, skipGate_source]
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, skipLevel_last, tag_last, tag_last, skipGate_sink]
    | cast k => rw [skipLevel_gate, tag_gate, tag_gate, skipGate_gate]

theorem skipGate_entrance (i : Fin (n + 1)) (s : Side) :
    skipGate j (tag i.castSucc s) = tag (j.succ.succAbove i).castSucc s := by
  rw [skipGate_tag, skipLevel_castSucc]

theorem skipGate_exit (i : Fin (n + 1)) (s : Side) :
    skipGate j (tag i.succ s) = tag (j.castSucc.succAbove i).succ s := by
  rw [skipGate_tag, skipLevel_succ]

end Ladder

namespace DiskChain

theorem formalContact_skipGate (p : Tag (n + 1) → Pt) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    formalContact (p ∘ skipGate j) k = formalContact p (skipLevel j k) := by
  simp only [formalContact, Function.comp_apply, skipGate_tag]

namespace WeakChain

variable (W : WeakChain (n + 1)) (j : Fin (n + 1)) (he : W.disk j.castSucc = W.disk j.succ)

include he in
theorem ordered_across (s : Side) :
    (W.disk j.castSucc).arcPos s (W.pos (tag j.castSucc.castSucc s)) ≤
      (W.disk j.castSucc).arcPos s (W.pos (tag j.succ.succ s)) := by
  have hr := W.ordered j.succ s
  rw [← he, Fin.castSucc_succ] at hr
  exact (W.ordered j.castSucc s).trans hr

include he in
theorem disk_eq_at_skip (i : Fin (n + 1)) :
    W.disk (j.succ.succAbove i) = W.disk (j.castSucc.succAbove i) := by
  by_cases hi : i = j
  · rw [hi, Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, he]
  · rw [succAbove_castSucc_eq_succAbove_succ hi]

def merge : WeakChain n where
  disk := W.disk ∘ j.succ.succAbove
  pos := W.pos ∘ skipGate j
  source := W.source
  sink := W.sink
  entrance_on i s := by
    simp only [Function.comp_apply, skipGate_entrance]
    exact W.entrance_on _ s
  exit_on i s := by
    simp only [Function.comp_apply, skipGate_exit, W.disk_eq_at_skip j he]
    exact W.exit_on _ s
  straddle k := W.straddle (j.succAbove k)
  centers := W.centers.comp (Fin.strictMono_succAbove _).monotone
  contacts := by
    simp only [formalContact_skipGate]
    exact W.contacts.comp (strictMono_skipLevel j).monotone
  ordered i s := by
    simp only [Function.comp_apply, skipGate_entrance, skipGate_exit]
    by_cases hi : i = j
    · rw [hi, Fin.succAbove_succ_self, Fin.succAbove_castSucc_self]
      exact W.ordered_across j he s
    · rw [succAbove_castSucc_eq_succAbove_succ hi]
      exact W.ordered _ s

@[simp] theorem merge_disk (i : Fin (n + 1)) :
    (W.merge j he).disk i = W.disk (j.succ.succAbove i) := rfl

@[simp] theorem merge_pos (a : Tag n) : (W.merge j he).pos a = W.pos (skipGate j a) := rfl

theorem range_merge_disk : Set.range (W.merge j he).disk = Set.range W.disk := by
  ext D
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨j.succ.succAbove i, rfl⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i = j.succ
    · exact ⟨j, by rw [merge_disk, Fin.succAbove_succ_self, hi, he]⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    exact ⟨k, rfl⟩

theorem merge_rail_of_ne {i : Fin (n + 1)} (hi : i ≠ j) (s : Side) :
    (W.merge j he).rail i s = W.rail (j.succ.succAbove i) s := by
  simp only [rail, formalRail, merge_disk, merge_pos, skipGate_entrance, skipGate_exit,
    succAbove_castSucc_eq_succAbove_succ hi]

theorem merge_rail (s : Side) :
    (W.merge j he).rail j s = W.rail j.castSucc s + W.rail j.succ s := by
  simp only [rail, formalRail, merge_disk, merge_pos, skipGate_entrance, skipGate_exit,
    Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, Fin.castSucc_succ, ← he,
    ← mul_add, sub_add_sub_cancel']

theorem merge_weight_rail_of_ne {i : Fin (n + 1)} (hi : i ≠ j) (s : Side) :
    (W.merge j he).weight (.rail i s) = W.weight (.rail (j.succ.succAbove i) s) :=
  W.merge_rail_of_ne j he hi s

theorem merge_weight_rail (s : Side) :
    (W.merge j he).weight (.rail j s) =
      W.weight (.rail j.castSucc s) + W.weight (.rail j.succ s) :=
  W.merge_rail j he s

theorem merge_railSum (s : Side) (k : Fin (n + 2)) :
    railSum (W.merge j he).weight s k = railSum W.weight s (skipLevel j k) := by
  unfold railSum
  induction k using Fin.induction with
  | zero => rw [skipLevel_zero, Fin.partialSum_zero, Fin.partialSum_zero]
  | succ i ih =>
    rw [Fin.partialSum_succ, ih, skipLevel_castSucc, skipLevel_succ]
    by_cases hi : i = j
    · subst i
      rw [Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, Fin.partialSum_succ,
        Fin.castSucc_succ, Fin.partialSum_succ, merge_weight_rail]
      exact (add_assoc _ _ _).symm
    · rw [succAbove_castSucc_eq_succAbove_succ hi, Fin.partialSum_succ,
        W.merge_weight_rail_of_ne j he hi]

theorem sum_merge_rail (s : Side) :
    ∑ i, (W.merge j he).rail i s = ∑ i, W.rail i s := by
  have h := W.merge_railSum j he s (Fin.last (n + 1))
  rw [skipLevel_last, railSum_last, railSum_last] at h
  exact h

end WeakChain
end DiskChain
end DelaunayStretch
