module

public import DelaunayStretch.Criticality.ActivePaths
import Mathlib.Tactic.Tauto

@[expose] public noncomputable section

namespace DelaunayStretch.Ladder
open Side

variable {n : ℕ} {a b c : Tag n} {e : Edge n} {i : Fin (n + 1)} {s : Side}

theorem Edge.level_le (e : Edge n) : e.left.level ≤ e.right.level := by
  cases e with
  | rung => exact le_rfl
  | rail j t => simpa only [left, right, level_tag] using j.castSucc_le_succ

theorem Edge.crosses_iff (e : Edge n) (i : Fin (n + 1)) :
    e.left.level ≤ i.castSucc ∧ i.castSucc < e.right.level ↔ ∃ s, e = .rail i s := by
  cases e with
  | rung j => simp [left, right, Tag.level]
  | rail j t => simp [left, right, le_antisymm_iff]

private theorem incidence_order (ha : (graph n).Adj (.inl a) (.inr e))
    (hc : (graph n).Adj (.inr e) (.inl c)) (hne : a ≠ c) :
    (a = e.left ∧ c = e.right) ∨ (a = e.right ∧ c = e.left) := by
  obtain rfl | rfl := ha <;> obtain rfl | rfl := hc
  · exact (hne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hne rfl).elim

theorem exists_rail_isSubwalk (p : (graph n).Walk (.inl a) (.inl b))
    (ha : a.level ≤ i.castSucc) (hb : i.castSucc < b.level) :
    ∃ s, (step (.rail i s)).IsSubwalk p := by
  induction p using walk_induction with
  | nil => exact (hb.not_ge ha).elim
  | cons a e c h₁ h₂ p ih =>
    rcases le_or_gt c.level i.castSucc with hc | hc
    · obtain ⟨s, hs⟩ := ih hc
      exact ⟨s, (hs.cons h₂).cons h₁⟩
    have hne : a ≠ c := fun h => hc.not_ge (h ▸ ha)
    rcases incidence_order h₁ h₂ hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨s, rfl⟩ := (e.crosses_iff i).mp ⟨ha, hc⟩
      exact ⟨s, .nil, p, rfl⟩
    · exact (hc.not_ge (e.level_le.trans ha)).elim

private theorem same_side_iff (i : Fin (n + 1)) (ha : (graph n).Adj (.inl a) (.inr e))
    (hc : (graph n).Adj (.inr e) (.inl c)) (hne : a ≠ c) :
    (a.level ≤ i.castSucc ↔ c.level ≤ i.castSucc) ↔
      Edge.rail i upper ≠ e ∧ Edge.rail i lower ≠ e := by
  have h : (e.left.level ≤ i.castSucc ↔ e.right.level ≤ i.castSucc) ↔
      Edge.rail i upper ≠ e ∧ Edge.rail i lower ≠ e := by
    cases e with
    | rung => simp [Edge.left, Edge.right, Tag.level]
    | rail j t => cases t <;> simp [Edge.left, Edge.right] <;> omega
  rcases incidence_order ha hc hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact iff_comm.trans h

theorem rail_cut_parity (p : (graph n).Walk (.inl a) (.inl b)) (hp : p.IsPath)
    (i : Fin (n + 1)) :
    (a.level ≤ i.castSucc ↔ b.level ≤ i.castSucc) ↔
      (Edge.rail i upper ∈ usedEdges p ↔ Edge.rail i lower ∈ usedEdges p) := by
  induction p using walk_induction with
  | nil => simp
  | cons a e c ha hc p ih =>
    obtain ⟨hp', htag⟩ := (SimpleGraph.Walk.cons_isPath_iff ha _).mp hp
    obtain ⟨hp'', he⟩ := (SimpleGraph.Walk.cons_isPath_iff hc _).mp hp'
    have hne : a ≠ c := by
      rintro rfl
      exact htag (by simp)
    have hcut := same_side_iff i ha hc hne
    specialize ih hp''
    have hmem (s : Side) : Edge.rail i s ∈ usedEdges (.cons ha (.cons hc p)) ↔
        Edge.rail i s = e ∨ Edge.rail i s ∈ usedEdges p := by simp
    rw [hmem, hmem]
    by_cases hu : Edge.rail i upper = e
    · subst e
      simp [he] at hcut ih ⊢
      tauto
    by_cases hl : Edge.rail i lower = e
    · subst e
      simp [he] at hcut ih ⊢
      tauto
    rw [or_iff_right hu, or_iff_right hl, ← ih, hcut.mpr ⟨hu, hl⟩]

theorem rail_mem_iff_not_mem_opposite_of_crossing
    (p : (graph n).Walk (.inl a) (.inl b)) (hp : p.IsPath)
    (ha : a.level ≤ i.castSucc) (hb : i.castSucc < b.level) (s : Side) :
    Edge.rail i s ∈ usedEdges p ↔ Edge.rail i s.opposite ∉ usedEdges p := by
  have h : ¬ (Edge.rail i upper ∈ usedEdges p ↔ Edge.rail i lower ∈ usedEdges p) :=
    fun h => hb.not_ge (((rail_cut_parity p hp i).mpr h).mp ha)
  cases s <;> simp only [opposite_upper, opposite_lower] <;> tauto

theorem mem_usedEdges_of_step_isSubwalk {p : (graph n).Walk (.inl a) (.inl b)}
    (h : (step e).IsSubwalk p) : e ∈ usedEdges p :=
  mem_usedEdges.mpr (h.support_subset (mem_support_step e))

theorem rail_mem_iff_not_mem_opposite (q : TerminalPath n) (i : Fin (n + 1)) (s : Side) :
    Edge.rail i s ∈ usedEdges q.val ↔ Edge.rail i s.opposite ∉ usedEdges q.val :=
  rail_mem_iff_not_mem_opposite_of_crossing q.val q.property
    (Fin.zero_le i.castSucc) (Fin.castSucc_lt_last i) s

theorem rail_side_eq {q : TerminalPath n} {t : Side}
    (hs : Edge.rail i s ∈ usedEdges q.val) (ht : Edge.rail i t ∈ usedEdges q.val) : s = t := by
  rcases s.eq_or_eq_opposite t with h | rfl
  · exact h
  · exact ((rail_mem_iff_not_mem_opposite q i t).mp ht hs).elim

theorem existsUnique_rail (q : TerminalPath n) (i : Fin (n + 1)) :
    ∃! s, Edge.rail i s ∈ usedEdges q.val := by
  obtain ⟨s, hs⟩ := exists_rail_isSubwalk q.val (Fin.zero_le i.castSucc) (Fin.castSucc_lt_last i)
  exact ⟨s, mem_usedEdges_of_step_isSubwalk hs,
    fun _ ht => rail_side_eq ht (mem_usedEdges_of_step_isSubwalk hs)⟩

theorem rail_mem_iff_isSubwalk (q : TerminalPath n) (i : Fin (n + 1)) (s : Side) :
    Edge.rail i s ∈ usedEdges q.val ↔ (step (.rail i s)).IsSubwalk q.val := by
  refine ⟨fun hs => ?_, mem_usedEdges_of_step_isSubwalk⟩
  obtain ⟨t, ht⟩ := exists_rail_isSubwalk q.val (Fin.zero_le i.castSucc) (Fin.castSucc_lt_last i)
  rw [rail_side_eq hs (mem_usedEdges_of_step_isSubwalk ht)]
  exact ht

theorem rail_decomposition {q : TerminalPath n} (hs : Edge.rail i s ∈ usedEdges q.val) :
    ∃ (p : (graph n).Walk (.inl .source) (.inl (tag i.castSucc s)))
      (r : (graph n).Walk (.inl (tag i.succ s)) (.inl .sink)),
      q.val = (p.append (step (.rail i s))).append r :=
  (rail_mem_iff_isSubwalk q i s).mp hs

variable {w v : Edge n → ℝ} {q : TerminalPath n}

theorem pathIncrement_eq_rail (hs : Edge.rail i s ∈ usedEdges q.val)
    (h : ∀ e, (∀ t, e ≠ .rail i t) → v e = w e) :
    pathIncrement w v q = v (.rail i s) - w (.rail i s) := by
  apply pathIncrement_eq_single hs
  intro e he hne
  apply h e
  rintro t rfl
  exact hne (congrArg (Edge.rail i) (rail_side_eq he hs))

theorem Active.rail_mem_of_not_critical (hq : Active w q)
    (h : ¬ Critical w (.rail i s.opposite)) : Edge.rail i s ∈ usedEdges q.val :=
  (rail_mem_iff_not_mem_opposite q i s).mpr fun he => h (hq.critical he)

def sourceDist (w : Edge n → ℝ) (a : Tag n) : ℝ :=
  pathDist (graph n) (cost w) (.inl .source) (.inl a)

@[simp] theorem sourceDist_sink (w : Edge n → ℝ) : sourceDist w .sink = P w := rfl

theorem Active.sourceDist_eq_walkCost (hq : Active w q) (hw : ∀ e, 0 ≤ w e)
    {p : (graph n).Walk (.inl .source) (.inl a)} {r : (graph n).Walk (.inl a) (.inl .sink)}
    (h : q.val = p.append r) : sourceDist w a = walkCost (cost w) p := by
  refine le_antisymm (pathDist_le_walkCost _ (cost_nonneg w hw) p) ?_
  apply le_csInf ⟨_, Set.mem_range_self p⟩
  rintro _ ⟨u, rfl⟩
  have hu : P w ≤ walkCost (cost w) (u.append r) :=
    pathDist_le_walkCost _ (cost_nonneg w hw) _
  unfold Active at hq
  rw [← hq, h, walkCost_append, walkCost_append] at hu
  exact le_of_add_le_add_right hu

@[simp] theorem sourceDist_source (hw : ∀ e, 0 ≤ w e) : sourceDist w .source = 0 := by
  obtain ⟨q, hq⟩ := exists_active hw
  exact hq.sourceDist_eq_walkCost hw (p := .nil) (r := q.val) rfl

theorem Active.sourceDist_step (hq : Active w q) (hw : ∀ e, 0 ≤ w e)
    (h : (step e).IsSubwalk q.val) :
    sourceDist w e.right = sourceDist w e.left + w e := by
  obtain ⟨p, r, he⟩ := h
  have hr := hq.sourceDist_eq_walkCost hw he
  rw [← SimpleGraph.Walk.append_assoc] at he
  rw [hr, hq.sourceDist_eq_walkCost hw he, walkCost_append, walkCost_step]

theorem Critical.sourceDist_rail (hs : Critical w (.rail i s)) (hw : ∀ e, 0 ≤ w e) :
    sourceDist w (tag i.succ s) = sourceDist w (tag i.castSucc s) + w (.rail i s) := by
  obtain ⟨q, hq, he⟩ := critical_iff_exists_active.mp hs
  exact hq.sourceDist_step hw ((rail_mem_iff_isSubwalk q i s).mp he)

theorem sourceDist_eq_railSum (hw : ∀ e, 0 ≤ w e) (s : Side) (k : Fin (n + 2))
    (h : ∀ j : Fin (n + 1), j.castSucc < k → Critical w (.rail j s)) :
    sourceDist w (tag k s) = railSum w s k := by
  induction k using Fin.induction with
  | zero => simp [sourceDist_source hw, railSum]
  | succ i ih =>
    rw [(h i i.castSucc_lt_succ).sourceDist_rail hw,
      ih fun j hj => h j (hj.trans i.castSucc_lt_succ)]
    exact (Fin.partialSum_succ _ i).symm

theorem P_eq_railSum_of_critical (hw : ∀ e, 0 ≤ w e) (s : Side)
    (h : ∀ i, Critical w (.rail i s)) : P w = railSum w s (Fin.last (n + 1)) := by
  simpa only [tag_last, sourceDist_sink] using
    sourceDist_eq_railSum hw s (Fin.last (n + 1)) (fun j _ => h j)

end DelaunayStretch.Ladder
