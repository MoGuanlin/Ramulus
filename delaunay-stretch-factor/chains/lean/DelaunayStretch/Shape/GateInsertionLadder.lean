module

public import DelaunayStretch.Shape.BudgetOppositeTilt

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side

variable {m n : ℕ}

namespace Ladder

variable (j : Fin n)

def collapseLevel : Fin (n + 3) → Fin (n + 2) := j.castSucc.succ.predAbove

@[simp] theorem collapseLevel_zero : collapseLevel j 0 = 0 := Fin.predAbove_right_zero

@[simp] theorem collapseLevel_last :
    collapseLevel j (Fin.last (n + 2)) = Fin.last (n + 1) := Fin.predAbove_right_last

@[simp] theorem collapseLevel_gate (k : Fin (n + 1)) :
    collapseLevel j k.castSucc.succ = (j.predAbove k).castSucc.succ := by
  rw [collapseLevel, Fin.succ_predAbove_succ, Fin.castSucc_predAbove_castSucc]

@[simp] theorem collapseLevel_left :
    collapseLevel j j.castSucc.succ.castSucc = j.castSucc.succ :=
  Fin.predAbove_castSucc_self _

@[simp] theorem collapseLevel_right :
    collapseLevel j j.castSucc.succ.succ = j.castSucc.succ :=
  Fin.predAbove_succ_self _

theorem collapseLevel_entrance (i : Fin (n + 1)) :
    collapseLevel j (j.castSucc.succ.succAbove i).castSucc = i.castSucc := by
  rw [collapseLevel, ← Fin.castSucc_succAbove_castSucc, Fin.predAbove_succAbove]

theorem collapseLevel_exit (i : Fin (n + 1)) :
    collapseLevel j (j.castSucc.succ.succAbove i).succ = i.succ := by
  rw [collapseLevel, ← Fin.succ_succAbove_succ]
  apply (Fin.strictMono_succAbove j.castSucc.succ.succ).injective
  exact Fin.succ_succAbove_predAbove (Fin.succAbove_ne _ _)

def collapseGate : Tag (n + 1) → Tag n
  | .source => .source
  | .gate k s => .gate (j.predAbove k) s
  | .sink => .sink

@[simp] theorem collapseGate_source : collapseGate j .source = .source := rfl
@[simp] theorem collapseGate_sink : collapseGate j .sink = .sink := rfl
@[simp] theorem collapseGate_gate (k : Fin (n + 1)) (s : Side) :
    collapseGate j (.gate k s) = .gate (j.predAbove k) s := rfl

@[simp] theorem collapseGate_tag (k : Fin (n + 3)) (s : Side) :
    collapseGate j (tag k s) = tag (collapseLevel j k) s := by
  cases k using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, collapseLevel_last, tag_last, tag_last, collapseGate_sink]
    | cast k => rw [collapseLevel_gate, tag_gate, tag_gate, collapseGate_gate]

variable (w : Edge n → ℝ) (f : ℝ)

def insertWeight : Edge (n + 1) → ℝ
  | .rail i s => j.castSucc.succ.insertNth (α := fun _ => ℝ) f (fun k => w (.rail k s)) i
  | .rung k => w (.rung (j.predAbove k))

@[simp] theorem insertWeight_rung (k : Fin (n + 1)) :
    insertWeight j w f (.rung k) = w (.rung (j.predAbove k)) := rfl

@[simp] theorem insertWeight_new (s : Side) :
    insertWeight j w f (.rail j.castSucc.succ s) = f :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _

@[simp] theorem insertWeight_old (i : Fin (n + 1)) (s : Side) :
    insertWeight j w f (.rail (j.castSucc.succ.succAbove i) s) = w (.rail i s) :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ _

theorem insertWeight_nonneg (hw : ∀ e, 0 ≤ w e) (hf : 0 ≤ f) :
    ∀ e, 0 ≤ insertWeight j w f e := by
  rintro (⟨i, s⟩ | k)
  · induction i using j.castSucc.succ.succAboveCases
    · rwa [insertWeight_new]
    · rw [insertWeight_old]
      exact hw _
  · exact hw _

theorem railSum_insertWeight (s : Side) (k : Fin (n + 3)) :
    railSum (insertWeight j w f) s k = railSum w s (collapseLevel j k) +
      if j.castSucc.succ.castSucc < k then f else 0 := by
  unfold railSum
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.partialSum_succ, ih]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
    rcases Fin.eq_self_or_eq_succAbove j.castSucc.succ i with rfl | ⟨i, rfl⟩
    · rw [collapseLevel_left, collapseLevel_right, insertWeight_new, ite_eq_right (lt_irrefl _),
        ite_eq_left le_rfl, add_zero]
    · rw [collapseLevel_entrance, collapseLevel_exit, insertWeight_old, Fin.partialSum_succ,
        add_right_comm]
      simp only [le_iff_lt_or_eq, Fin.ne_succAbove, or_false]

theorem railSum_sub_insertWeight (k : Fin (n + 3)) :
    railSum (insertWeight j w f) upper k - railSum (insertWeight j w f) lower k =
      railSum w upper (collapseLevel j k) - railSum w lower (collapseLevel j k) := by
  rw [railSum_insertWeight, railSum_insertWeight, add_sub_add_right_eq_sub]

theorem P_insertWeight (hw : ∀ e, 0 ≤ w e) (hf : 0 ≤ f)
    (hend : railSum w upper (Fin.last (n + 1)) = railSum w lower (Fin.last (n + 1)))
    (hg : ∀ k : Fin n, |railSum w upper k.castSucc.succ - railSum w lower k.castSucc.succ| ≤
      w (.rung k)) :
    P (insertWeight j w f) = P w + f := by
  have finish (s : Side) :
      railSum (insertWeight j w f) s (Fin.last (n + 2)) =
        railSum w s (Fin.last (n + 1)) + f := by
    rw [railSum_insertWeight, collapseLevel_last, ite_eq_left (Fin.castSucc_lt_last _)]
  rw [P_eq_railSum w hw hend hg, ← finish]
  apply P_eq_railSum _ (insertWeight_nonneg j w f hw hf)
  · rw [finish, finish, hend]
  · intro k
    rw [railSum_sub_insertWeight, collapseLevel_gate, insertWeight_rung]
    exact hg _

end Ladder

namespace DiskChain

section Marks

variable (j : Fin n) (marks : Finset (Fin (n + 1)))

def insertMarks : Finset (Fin (n + 2)) :=
  insert j.castSucc.succ (marks.map j.castSucc.succ.succAboveEmb)

theorem mem_insertMarks (k : Fin (n + 2)) :
    k ∈ insertMarks j marks ↔
      k = j.castSucc.succ ∨ ∃ i ∈ marks, j.castSucc.succ.succAbove i = k := by
  rw [insertMarks, Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb]

@[simp] theorem card_insertMarks : (insertMarks j marks).card = marks.card + 1 := by
  rw [insertMarks, Finset.card_insert_of_notMem, Finset.card_map]
  simp [Finset.mem_map]

@[simp] theorem card_compl_insertMarks : (insertMarks j marks)ᶜ.card = marksᶜ.card := by
  rw [Finset.card_compl, card_insertMarks, Finset.card_compl, Fintype.card_fin,
    Fintype.card_fin, Nat.succ_sub_succ_eq_sub]

end Marks

variable {C : DiskChain n} {D : DiskChain (n + 1)} {j : Fin n} {f : ℝ}
  {marks : Finset (Fin (n + 1))}

theorem Admissible.insert_marks (ha : C.Admissible m marks) (hspare : marks.card ≤ 1)
    (hnew : D.Eligible j.castSucc.succ)
    (hold : ∀ i ∈ marks, D.Eligible (j.castSucc.succ.succAbove i)) :
    D.Admissible m (insertMarks j marks) := by
  refine ⟨?_, by rw [card_compl_insertMarks]; exact ha.ordinary,
    by rw [card_insertMarks]; exact Nat.succ_le_succ hspare⟩
  intro k hk
  rcases (mem_insertMarks j marks k).mp hk with rfl | ⟨i, hi, rfl⟩
  · exact hnew
  · exact hold i hi

structure GateInsertionLadder (C : DiskChain n) (D : DiskChain (n + 1))
    (j : Fin n) (f : ℝ) : Prop where
  old_rail : ∀ i s, D.rail (j.castSucc.succ.succAbove i) s = C.rail i s
  new_rail : ∀ s, D.rail j.castSucc.succ s = f
  g_eq : ∀ k, D.g k = C.g (collapseLevel j k)

namespace GateInsertionLadder

variable (h : C.GateInsertionLadder D j f)
include h

theorem weight_eq : D.weight = insertWeight j C.weight f := by
  funext e
  rcases e with ⟨i, s⟩ | k
  · induction i using j.castSucc.succ.succAboveCases
    · rw [insertWeight_new]
      exact h.new_rail s
    · rw [insertWeight_old]
      exact h.old_rail _ s
  · rw [insertWeight_rung, weight, weight, h.g_eq, collapseLevel_gate]

theorem h_eq (k : Fin (n + 3)) : D.h k = C.h (collapseLevel j k) := by
  rw [DiskChain.h, DiskChain.h, h.g_eq]

theorem d_eq (k : Fin (n + 3)) : D.d k = C.d (collapseLevel j k) := by
  rw [d, h.weight_eq, railSum_sub_insertWeight]
  rfl

theorem hasPureLabels_iff : D.HasPureLabels ↔ C.HasPureLabels := by
  simp only [hasPureLabels_iff_gate_bounds, h.d_eq, h.h_eq]
  constructor
  · intro hd l
    obtain ⟨k, rfl⟩ := Fin.predAbove_surjective j.castSucc.succ l
    exact hd k
  · exact fun hc _ => hc _

variable (hc : C.HasPureLabels)
include hc

theorem pure_labels : D.HasPureLabels := h.hasPureLabels_iff.mpr hc

theorem P_eq : D.P = C.P + f := by
  have hf := (D.rail_nonneg _ upper).trans_eq (h.new_rail upper)
  rw [DiskChain.P, h.weight_eq]
  exact P_insertWeight j C.weight f C.weight_nonneg hf (sub_eq_zero.mp hc.1) hc.2

end GateInsertionLadder

open SignedCircleCosts

def InsertedChords (C : DiskChain n) (D : DiskChain (n + 1)) (j : Fin n)
    (e : Pt ≃ₗᵢ[ℝ] Pt) : Prop :=
  ∀ k, formalChord D.pos k = e (formalChord C.pos (collapseLevel j k))

variable {e : Pt ≃ₗᵢ[ℝ] Pt} {ℓ : ℝ}

namespace InsertedChords

variable (h : C.InsertedChords D j e)
include h

theorem g_eq (k : Fin (n + 3)) : D.g k = C.g (collapseLevel j k) := by
  rw [g, g, dist_eq_norm, dist_eq_norm]
  exact (congrArg (‖·‖) (h k)).trans (e.norm_map _)

theorem eligible_new : D.Eligible j.castSucc.succ := by
  rw [eligible_iff_formalChord, h _, h _, collapseLevel_left, collapseLevel_right]
  exact ⟨Fin.succ_ne_zero _, Fin.castSucc_ne_last j.succ, rfl⟩

theorem eligible_old_iff (i : Fin (n + 1)) :
    D.Eligible (j.castSucc.succ.succAbove i) ↔ C.Eligible i := by
  have hl : j.castSucc.succ ≠ Fin.last (n + 1) := Fin.castSucc_ne_last j.succ
  simp only [eligible_iff_formalChord, ne_eq, Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero _),
    Fin.succAbove_eq_last_iff hl, h _, collapseLevel_entrance, collapseLevel_exit,
    e.injective.eq_iff]

theorem admissible (ha : C.Admissible m marks) (hspare : marks.card ≤ 1) :
    D.Admissible m (insertMarks j marks) :=
  ha.insert_marks hspare h.eligible_new fun i hi => (h.eligible_old_iff i).mpr (ha.eligible i hi)

theorem ladder (hr : ∀ i s, D.rail (j.castSucc.succ.succAbove i) s = C.rail i s)
    (ht : dist (D.pos (tag j.castSucc.succ.castSucc upper))
      (D.pos (tag j.castSucc.succ.succ upper)) = ℓ) :
    C.GateInsertionLadder D j (parallelRail (C.h j.castSucc.succ) ℓ) := by
  refine ⟨hr, fun s => ?_, h.g_eq⟩
  rw [h.eligible_new.dist_tips] at ht
  rw [h.eligible_new.rail_eq, ht, DiskChain.h, h.g_eq, collapseLevel_left]
  rfl

end InsertedChords

end DiskChain
end DelaunayStretch
