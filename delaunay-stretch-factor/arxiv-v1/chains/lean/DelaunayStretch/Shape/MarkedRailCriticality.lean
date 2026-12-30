module

public import DelaunayStretch.Shape.OrdinaryRailCriticality

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side

variable {n : ℕ}

namespace Ladder

variable {q : TerminalPath n} {j : Fin n} {s : Side}

private theorem not_rung_arrival (hin : Edge.rail j.castSucc s ∈ usedEdges q.val)
    (ha : (graph n).Adj (.inr (.rung j)) (.inl (.gate j s))) :
    (⟨(.inr (.rung j), .inl (.gate j s)), ha⟩ : (graph n).Dart) ∉ q.val.darts := by
  intro hg
  have hr := (rail_mem_iff_isSubwalk q j.castSucc s).mp hin
  let d : (graph n).Dart :=
    ⟨(.inr (.rail j.castSucc s), .inl (tag j.castSucc.succ s)), Or.inr rfl⟩
  have hd : d ∈ q.val.darts := hr.darts_subset (.tail _ (.head _))
  have hu : (q.val.darts.map (·.snd)).Nodup := by
    rw [q.val.map_snd_darts]
    exact q.property.support_nodup.tail
  have he := List.inj_on_of_nodup_map hu hd hg (congrArg Sum.inl (tag_gate j s))
  have hf : (Sum.inr (.rail j.castSucc s) : Node n) = .inr (.rung j) :=
    congrArg (fun a : (graph n).Dart => a.fst) he
  cases hf

theorem rung_traversal_of_rail_switch (hin : Edge.rail j.castSucc s ∈ usedEdges q.val)
    (hout : Edge.rail j.succ s.opposite ∈ usedEdges q.val) :
    (s = upper ∧ (step (.rung j)).IsSubwalk q.val) ∨
      (s = lower ∧ (step (.rung j)).reverse.IsSubwalk q.val) := by
  have hg : Edge.rung j ∈ usedEdges q.val := by
    by_contra hn
    exact (rail_mem_iff_not_mem_opposite q j.succ s).mp
      (rail_succ_mem_of_rung_notMem hn hin) hout
  rcases step_or_reverse_of_mem_usedEdges q.property hg with h | h
  · refine Or.inl ⟨?_, h⟩
    cases s with
    | upper => rfl
    | lower => exact (not_rung_arrival hin (Or.inr rfl) (h.darts_subset (.tail _ (.head _)))).elim
  · refine Or.inr ⟨?_, h⟩
    cases s with
    | lower => rfl
    | upper => exact (not_rung_arrival hin (Or.inl rfl) (h.darts_subset (.tail _ (.head _)))).elim

variable {w : Edge n → ℝ} {i : Fin (n + 1)}

theorem Active.sourceDist_of_rail_switch (hq : Active w q) (hw : ∀ e, 0 ≤ w e)
    (hin : Edge.rail j.castSucc s ∈ usedEdges q.val)
    (hout : Edge.rail j.succ s.opposite ∈ usedEdges q.val) :
    sourceDist w (tag j.castSucc.succ s.opposite) =
      sourceDist w (tag j.castSucc.succ s) + w (.rung j) := by
  rw [tag_gate, tag_gate]
  rcases rung_traversal_of_rail_switch hin hout with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact hq.sourceDist_step hw h
  · exact hq.sourceDist_reverse_step hw h

theorem sourceDist_le_add_rail (hw : ∀ e, 0 ≤ w e) (i : Fin (n + 1)) (s : Side) :
    sourceDist w (tag i.succ s) ≤ sourceDist w (tag i.castSucc s) + w (.rail i s) := by
  have hc := cost_nonneg w hw
  obtain ⟨p, hp⟩ := exists_shortest_path _ hc ⟨purePrefix s i.castSucc⟩
  have h := pathDist_le_walkCost _ hc (p.val.append (step (.rail i s)))
  erw [walkCost_append, hp, walkCost_step] at h
  exact h

variable {k : Fin n} (hw : ∀ e, 0 ≤ w e) (hj : j.succ = i) (hk : k.castSucc = i)
  (hl : Critical w (.rail j.castSucc s)) (hr : Critical w (.rail k.succ s))
include hw hj hk hl hr

theorem sourceDist_of_unused_rail (hn : ¬ Critical w (.rail i s)) :
    sourceDist w (tag i.succ s) = sourceDist w (tag i.castSucc s) +
      w (.rung j) + w (.rail i s.opposite) + w (.rung k) := by
  obtain ⟨p, hp, hleft⟩ := critical_iff_exists_active.mp hl
  obtain ⟨q, hq, hright⟩ := critical_iff_exists_active.mp hr
  have hmid (r : TerminalPath n) (ha : Active w r) :
      Edge.rail i s.opposite ∈ usedEdges r.val :=
    ha.rail_mem_of_not_critical (by rwa [opposite_opposite])
  have h₁ := hp.sourceDist_of_rail_switch hw hleft (by rw [hj]; exact hmid p hp)
  have h₂ := hq.sourceDist_of_rail_switch hw (j := k) (s := s.opposite)
    (by rw [hk]; exact hmid q hq) (by rwa [opposite_opposite])
  rw [← Fin.castSucc_succ, hj] at h₁
  rw [hk, opposite_opposite] at h₂
  rw [h₂, (hp.critical (hmid p hp)).sourceDist_rail hw, h₁]

theorem critical_rail_of_lt_detour
    (hlt : w (.rail i s) < w (.rung j) + w (.rail i s.opposite) + w (.rung k)) :
    Critical w (.rail i s) := by
  by_contra hn
  apply hlt.not_ge
  simpa only [sourceDist_of_unused_rail hw hj hk hl hr hn, add_assoc, add_le_add_iff_left]
    using sourceDist_le_add_rail hw i s

end Ladder

namespace DiskChain

variable {C : DiskChain n} {i : Fin (n + 1)}

theorem Eligible.critical_rail_of_neighbors (he : C.Eligible i) {j k : Fin n}
    (hj : j.succ = i) (hk : k.castSucc = i) {s : Side}
    (hl : Critical C.weight (.rail j.castSucc s)) (hr : Critical C.weight (.rail k.succ s)) :
    Critical C.weight (.rail i s) := by
  apply critical_rail_of_lt_detour C.weight_nonneg hj hk hl hr
  simp only [weight, he.rail_eq]
  exact (lt_add_of_pos_left _ (C.g_pos j)).trans (lt_add_of_pos_right _ (C.g_pos k))

namespace IsBudgetMaximizer

variable {m : ℕ} {marks : Finset (Fin (n + 1))} (h : C.IsBudgetMaximizer m marks)
include h

theorem critical_rail_of_marked (hi : i ∈ marks) (s : Side) :
    Critical C.weight (.rail i s) := by
  have he := h.eligible i hi
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero he.1
  obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last he.2.1
  have hl := h.ordinary_of_ne_mark hi (j.castSucc_lt_succ.trans_eq hj).ne
  have hr := h.ordinary_of_ne_mark hi (hk.symm.trans_lt k.castSucc_lt_succ).ne'
  exact he.critical_rail_of_neighbors hj hk
    (h.critical_rail_of_ordinary hl s) (h.critical_rail_of_ordinary hr s)

theorem critical_rail (i : Fin (n + 1)) (s : Side) : Critical C.weight (.rail i s) := by
  by_cases hi : i ∈ marks
  · exact h.critical_rail_of_marked hi s
  · exact h.critical_rail_of_ordinary hi s

end IsBudgetMaximizer
end DiskChain
end DelaunayStretch
