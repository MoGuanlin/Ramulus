module

public import DelaunayStretch.Criticality.RungCriticality

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side

variable {n m : ℕ}

namespace Ladder

variable {a b : Tag n} {e : Edge n} {w : Edge n → ℝ} {q : TerminalPath n}

theorem step_or_reverse_of_mem_usedEdges {p : (graph n).Walk (.inl a) (.inl b)}
    (hp : p.IsPath) (he : e ∈ usedEdges p) :
    (step e).IsSubwalk p ∨ (step e).reverse.IsSubwalk p := by
  induction p using walk_induction with
  | nil => simp at he
  | cons a f c ha hc p ih =>
    have hm : e = f ∨ e ∈ usedEdges p := by simpa using he
    rcases hm with rfl | hm
    · have hne : a ≠ c := by
        rintro rfl
        exact ((SimpleGraph.Walk.cons_isPath_iff ha _).mp hp).2 (by simp)
      obtain rfl | rfl := ha <;> obtain rfl | rfl := hc
      · exact (hne rfl).elim
      · exact Or.inl ⟨.nil, p, rfl⟩
      · exact Or.inr ⟨.nil, p, rfl⟩
      · exact (hne rfl).elim
    · exact (ih hp.of_cons.of_cons hm).imp (fun h => (h.cons hc).cons ha)
        (fun h => (h.cons hc).cons ha)

theorem Active.sourceDist_reverse_step (hq : Active w q) (hw : ∀ e, 0 ≤ w e)
    (h : (step e).reverse.IsSubwalk q.val) :
    sourceDist w e.left = sourceDist w e.right + w e := by
  obtain ⟨p, r, he⟩ := h
  have hl := hq.sourceDist_eq_walkCost hw he
  rw [← SimpleGraph.Walk.append_assoc] at he
  rw [hl, hq.sourceDist_eq_walkCost hw he, walkCost_append, walkCost_reverse _ (cost_comm w),
    walkCost_step]

theorem Critical.abs_sourceDist_sub_eq (hc : Critical w e) (hw : ∀ e, 0 ≤ w e) :
    |sourceDist w e.left - sourceDist w e.right| = w e := by
  obtain ⟨q, hq, he⟩ := critical_iff_exists_active.mp hc
  rcases step_or_reverse_of_mem_usedEdges q.property he with h | h
  · rw [abs_sub_comm, hq.sourceDist_step hw h, add_sub_cancel_left, abs_of_nonneg (hw e)]
  · rw [hq.sourceDist_reverse_step hw h, add_sub_cancel_left, abs_of_nonneg (hw e)]

def pureSuffix (s : Side) : (l : Fin (n + 2)) →
    (graph n).Walk (.inl (tag l s)) (.inl .sink) :=
  Fin.reverseInduction
    (SimpleGraph.Walk.nil.copy (congrArg Sum.inl (tag_last s).symm) rfl)
    fun i p => (step (.rail i s)).append p

@[simp] theorem pureSuffix_last (s : Side) :
    pureSuffix s (Fin.last (n + 1)) =
      SimpleGraph.Walk.nil.copy (congrArg Sum.inl (tag_last s).symm) rfl := by
  erw [pureSuffix, Fin.reverseInduction_last]

theorem pureSuffix_castSucc (s : Side) (i : Fin (n + 1)) :
    pureSuffix s i.castSucc = (step (.rail i s)).append (pureSuffix s i.succ) := by
  erw [pureSuffix, Fin.reverseInduction_castSucc]
  rfl

theorem purePrefix_append_pureSuffix (s : Side) (l : Fin (n + 2)) :
    (purePrefix s l).append (pureSuffix s l) = (purePath s).val := by
  induction l using Fin.reverseInduction with
  | last =>
    apply SimpleGraph.Walk.ext_support
    simp [SimpleGraph.Walk.support_append, purePath]
  | cast i ih =>
    erw [pureSuffix_castSucc, SimpleGraph.Walk.append_assoc, ← purePrefix_succ, ih]

theorem isPath_pureSuffix (s : Side) (l : Fin (n + 2)) : (pureSuffix s l).IsPath := by
  have hp := (purePath (n := n) s).property
  rw [← purePrefix_append_pureSuffix s l] at hp
  exact hp.of_append_right

theorem walkCost_pureSuffix (w : Edge n → ℝ) (s : Side) (l : Fin (n + 2)) :
    walkCost (cost w) (pureSuffix s l) = railSum w s (Fin.last (n + 1)) - railSum w s l := by
  rw [eq_sub_iff_add_eq', ← walkCost_purePrefix, ← walkCost_append,
    purePrefix_append_pureSuffix, walkCost_purePath]

theorem mem_pureSuffix {s : Side} {l : Fin (n + 2)} {x : Node n}
    (hx : x ∈ (pureSuffix s l).support) :
    (∃ k, l ≤ k ∧ x = .inl (tag k s)) ∨
      ∃ i : Fin (n + 1), l ≤ i.castSucc ∧ x = .inr (.rail i s) := by
  induction l using Fin.reverseInduction with
  | last =>
    simp at hx
    exact Or.inl ⟨_, le_rfl, by rw [tag_last, hx]⟩
  | cast i ih =>
    rw [pureSuffix_castSucc] at hx
    change x ∈ Sum.inl (tag i.castSucc s) :: Sum.inr (.rail i s) ::
      (pureSuffix s i.succ).support at hx
    rcases List.mem_cons.mp hx with h | hx
    · exact Or.inl ⟨_, le_rfl, h⟩
    rcases List.mem_cons.mp hx with h | hx
    · exact Or.inr ⟨i, le_rfl, h⟩
    rcases ih hx with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · exact Or.inl ⟨k, i.castSucc_le_succ.trans hk, h⟩
    · exact Or.inr ⟨k, i.castSucc_le_succ.trans hk, h⟩

theorem rung_notMem_pureSuffix (s : Side) (l : Fin (n + 2)) (j : Fin n) :
    Sum.inr (Edge.rung j) ∉ (pureSuffix s l).support := by
  intro hx
  rcases mem_pureSuffix hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem disjoint_purePrefix_pureSuffix (s : Side) (j : Fin n) :
    (purePrefix s j.castSucc.succ).support.Disjoint
      (pureSuffix s.opposite j.castSucc.succ).support := by
  intro x hp hr
  rcases mem_pureSuffix hr with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩
  · have h := level_le_of_mem_purePrefix hp
    rw [level_tag] at h
    obtain rfl := h.antisymm hk
    rw [support_purePrefix_succ, List.mem_append] at hp
    rcases hp with hp | hp
    · have h := level_le_of_mem_purePrefix hp
      rw [level_tag] at h
      exact j.castSucc.castSucc_lt_succ.not_ge h
    · cases s <;> simp at hp
  · exact hi.not_gt ((rail_mem_purePrefix_iff _ _ _ _).mp hp).1

theorem support_gateWalk_opposite (j : Fin n) (s : Side) :
    (gateWalk j.castSucc.succ s s.opposite).support =
      [.inl (tag j.castSucc.succ s), .inr (.rung j), .inl (tag j.castSucc.succ s.opposite)] := by
  cases s <;> simp [gateWalk, crossGate] <;> rfl

theorem walkCost_gateWalk_opposite (w : Edge n → ℝ) (j : Fin n) (s : Side) :
    walkCost (cost w) (gateWalk j.castSucc.succ s s.opposite) = w (.rung j) := by
  cases s <;> simp [gateWalk, crossGate, walkCost_reverse _ (cost_comm w)]

def singleRungWalk (j : Fin n) (s : Side) : (graph n).Walk (.inl .source) (.inl .sink) :=
  let l := j.castSucc.succ
  ((purePrefix s l).append (gateWalk l s s.opposite)).append (pureSuffix s.opposite l)

theorem support_singleRungWalk (j : Fin n) (s : Side) :
    (singleRungWalk j s).support = (purePrefix s j.castSucc.succ).support ++
      .inr (.rung j) :: (pureSuffix s.opposite j.castSucc.succ).support := by
  rw [singleRungWalk, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
    support_gateWalk_opposite, List.append_assoc]
  simp only [List.tail_cons, List.cons_append, List.nil_append, SimpleGraph.Walk.cons_tail_support]

theorem isPath_singleRungWalk (j : Fin n) (s : Side) : (singleRungWalk j s).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_singleRungWalk]
  refine (isPath_purePrefix _ _).support_nodup.append
    (.cons (rung_notMem_pureSuffix _ _ _) (isPath_pureSuffix _ _).support_nodup) ?_
  intro x hp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact rung_notMem_purePrefix _ _ _ hp
  · exact disjoint_purePrefix_pureSuffix s j hp hr

def singleRungPath (j : Fin n) (s : Side) : TerminalPath n :=
  ⟨singleRungWalk j s, isPath_singleRungWalk j s⟩

@[simp] theorem rung_mem_singleRungPath_iff (j k : Fin n) (s : Side) :
    Sum.inr (Edge.rung k) ∈ (singleRungPath j s).val.support ↔ k = j := by
  simp [singleRungPath, support_singleRungWalk, rung_notMem_purePrefix, rung_notMem_pureSuffix]

theorem walkCost_singleRungPath (w : Edge n → ℝ) (j : Fin n) (s : Side) :
    walkCost (cost w) (singleRungPath j s).val = railSum w s j.castSucc.succ + w (.rung j) +
      (railSum w s.opposite (Fin.last (n + 1)) - railSum w s.opposite j.castSucc.succ) := by
  change walkCost (cost w) (singleRungWalk j s) = _
  rw [singleRungWalk, walkCost_append, walkCost_append, walkCost_purePrefix,
    walkCost_gateWalk_opposite, walkCost_pureSuffix]

theorem active_singleRungPath_iff (j : Fin n) (s : Side) (h : Active w (purePath s.opposite)) :
    Active w (singleRungPath j s) ↔
      railSum w s.opposite j.castSucc.succ - railSum w s j.castSucc.succ = w (.rung j) := by
  rw [Active, walkCost_singleRungPath, ← h, walkCost_purePath, ← eq_sub_iff_add_eq,
    sub_sub_cancel, sub_eq_iff_eq_add', eq_comm]

theorem critical_rung_iff_abs_sub_eq (hw : ∀ e, 0 ≤ w e)
    (hc : ∀ i s, Critical w (.rail i s)) (j : Fin n) :
    Critical w (.rung j) ↔
      |railSum w upper j.castSucc.succ - railSum w lower j.castSucc.succ| = w (.rung j) := by
  constructor
  · intro hg
    have h (s : Side) : sourceDist w (.gate j s) = railSum w s j.castSucc.succ := by
      rw [← tag_gate j s]
      exact sourceDist_eq_railSum hw s _ fun i _ => hc i s
    simpa only [Edge.left, Edge.right, h] using hg.abs_sourceDist_sub_eq hw
  · intro hg
    have cross (s : Side)
        (he : railSum w s.opposite j.castSucc.succ - railSum w s j.castSucc.succ = w (.rung j)) :
        Critical w (.rung j) := by
      have hp := (active_purePath_iff hw s.opposite).mpr fun i => hc i _
      exact ((active_singleRungPath_iff j s hp).mpr he).critical (by simp)
    rcases (abs_eq (hw _)).mp hg with h | h
    · exact cross lower h
    · exact cross upper (by rw [opposite_upper, ← neg_sub, h, neg_neg])

end Ladder

namespace DiskChain

variable (C : DiskChain n)

theorem critical_rails_iff_pure_labels :
    (∀ i s, Critical C.weight (.rail i s)) ↔
      C.d (Fin.last (n + 1)) = 0 ∧ ∀ j : Fin n, |C.d j.castSucc.succ| ≤ C.g j.castSucc.succ := by
  constructor
  · intro hc
    obtain ⟨hd, hg⟩ := C.pure_labels_of_critical_rails hc
    exact ⟨hd, fun _ => hg _⟩
  · rintro ⟨hd, hg⟩ i s
    have he := sub_eq_zero.mp hd
    have hp := P_eq_railSum C.weight C.weight_nonneg he hg
    apply (active_purePath_iff C.weight_nonneg s).mp _ i
    rw [Active, walkCost_purePath, hp]
    cases s
    · rfl
    · exact he.symm

theorem critical_rung_iff_abs_d_eq (hc : ∀ i s, Critical C.weight (.rail i s)) (j : Fin n) :
    Critical C.weight (.rung j) ↔ |C.d j.castSucc.succ| = C.g j.castSucc.succ :=
  critical_rung_iff_abs_sub_eq C.weight_nonneg hc j

end DiskChain

end DelaunayStretch
