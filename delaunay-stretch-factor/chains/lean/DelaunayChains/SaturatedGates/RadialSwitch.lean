import DelaunayChains.SaturatedGates.MaximizerBalance
import DelaunayChains.SaturatedGates.RadialCompetitor
import DelaunayChains.SaturatedGates.RailPairChange

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side SimpleGraph

variable {n : ℕ} {j : Fin n} {s t : Side}

section Switch

variable (p : (graph n).Path (.inl .source) (.inl .sink))

private theorem same_tag_of_no_rung
    {v : (graph n).Walk (.inl (tag j.castSucc.succ s)) (.inl (tag j.castSucc.succ t))}
    (hv : v.IsSubwalk p.val) (hg : Sum.inr (.rung j) ∉ v.support) : s = t := by
  by_contra hst
  obtain ⟨x, h, v, rfl⟩ := Walk.exists_eq_cons_of_ne (by simp [hst]) v
  rcases x with x | e
  · cases h
  have hb := subwalk_edge_bounds p hv (e := e) (by simp)
  rcases gate_incident j s h with rfl | rfl | rfl
  · simp [Edge.left, Edge.right, -tag_gate] at hb
  · exact hg (by simp)
  · simp [Edge.left, Edge.right, -tag_gate] at hb

private theorem rung_subwalk (hj : Sum.inr (.rung j) ∈ p.val.support) :
    ∃ (s t : Side) (m : (graph n).Walk (.inl (tag j.castSucc.succ s))
        (.inl (tag j.castSucc.succ t))),
      s ≠ t ∧ Sum.inr (.rung j) ∈ m.support ∧
      (∀ w, walkCost (cost w) m = w (.rung j)) ∧ m.IsSubwalk p.val := by
  rcases subdivision_traversed p.property hj with h | h
  · refine ⟨upper, lower, ?_⟩
    rw [tag_gate, tag_gate]
    exact ⟨step (.rung j), by decide, .tail _ (.head _), fun w => walkCost_step w _, h⟩
  · refine ⟨lower, upper, ?_⟩
    rw [tag_gate, tag_gate]
    refine ⟨(step (.rung j)).reverse, by decide, .tail _ (.head _), fun w => ?_, h⟩
    have hs (a b : Node n) : cost w a b = cost w b a := by cases a <;> cases b <;> rfl
    exact (walkCost_reverse _ hs (step (.rung j))).trans (walkCost_step w _)

theorem switch_subwalk (hj : Sum.inr (.rung j) ∈ p.val.support) :
    ∃ (s t : Side) (m : (graph n).Walk (.inl (tag j.castSucc.succ s))
        (.inl (tag j.castSucc.succ t))),
      s ≠ t ∧ Sum.inr (.rung j) ∈ m.support ∧ (∀ w, walkCost (cost w) m = w (.rung j)) ∧
      (((step (.rail j.castSucc s)).append m).append (step (.rail j.succ t))).IsSubwalk p.val := by
  obtain ⟨s, t, m, hst, hm, hc, q, r, he⟩ := rung_subwalk p hj
  have hp := p.property
  rw [he] at hp
  have hq : q.IsSubwalk p.val := by
    rw [← Walk.append_assoc] at he
    exact Walk.isSubwalk_of_append_left he
  have hr := Walk.isSubwalk_of_append_right he
  have hleft : Sum.inr (.rung j) ∉ q.support := fun h =>
    hp.of_append_left.ne_of_mem_support_of_append (by simp) h hm rfl
  have hright : Sum.inr (.rung j) ∉ r.support := fun h =>
    hp.ne_of_mem_support_of_append (by simp) (by simp [hm]) h rfl
  obtain ⟨a, ⟨q₀, u, hu⟩, _⟩ := one_forward_rail hp.of_append_left.of_append_left
    j.castSucc (Nat.zero_le _) (by simp [column])
  obtain ⟨b, ⟨v, r₀, hv⟩, _⟩ := one_forward_rail hp.of_append_right
    j.succ (by simp [column]) j.succ.isLt
  rw [← Walk.append_assoc] at hv
  have huq := Walk.isSubwalk_of_append_right hu
  have hvr := Walk.isSubwalk_of_append_left hv
  have ha : a = s := same_tag_of_no_rung p (huq.trans hq) (fun h => hleft (huq.support_subset h))
  have hb : t = b := same_tag_of_no_rung p (hvr.trans hr) (fun h => hright (hvr.support_subset h))
  subst a b
  have pu := Walk.isPath_of_isSubwalk huq hp.of_append_left.of_append_left
  have pv := Walk.isPath_of_isSubwalk hvr hp.of_append_right
  erw [(Walk.isPath_iff_nil.mp pu).eq_nil, Walk.append_nil] at hu
  erw [(Walk.isPath_iff_nil.mp pv).eq_nil, Walk.nil_append] at hv
  refine ⟨s, t, m, hst, hm, hc, q₀, r₀, ?_⟩
  erw [he, hu, hv, Walk.append_assoc, Walk.append_assoc q₀, Walk.append_assoc q₀]
  rfl

end Switch

variable {C A : DiskChain n} {i : Fin (n + 1)}

theorem Wedge.cheaper_via_entrance (h : Wedge C i s) :
    ∃ v : (graph n).Walk (.inl (tag i.castSucc (opposite s))) (.inl (tag i.succ s)),
      walkCost (cost C.weight) v < C.rail i (opposite s) + C.g i.succ := by
  obtain ⟨g, _, hg⟩ := exists_gate_walk C i.castSucc (opposite s) s (by cases s <;> decide)
  refine ⟨g.val.append (step (.rail i s)), ?_⟩
  erw [walkCost_append, hg, walkCost_step, DiskChain.weight, h.zero, add_zero,
    add_comm (C.rail i (opposite s))]
  exact h.gate_lt

theorem Wedge.exit_gate_lt (h : Wedge C i s) :
    C.g i.succ < C.g i.castSucc + C.rail i (opposite s) := by
  rw [g_eq_dist_opposite C i.succ s, g_eq_dist_opposite C i.castSucc s, ← h.apex_eq]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_right (dist_lt_rail h.pos) _)

theorem Wedge.cheaper_via_exit (h : Wedge C i s) :
    ∃ v : (graph n).Walk (.inl (tag i.castSucc s)) (.inl (tag i.succ (opposite s))),
      walkCost (cost C.weight) v < C.g i.castSucc + C.rail i (opposite s) := by
  obtain ⟨g, _, hg⟩ := exists_gate_walk C i.succ s (opposite s) (by cases s <;> decide)
  refine ⟨(step (.rail i s)).append g.val, ?_⟩
  erw [walkCost_append, walkCost_step, hg, DiskChain.weight, h.zero, zero_add]
  exact h.exit_gate_lt

theorem P_lt_of_cheaper_subwalk {a b : Node n}
    {p : (graph n).Walk (.inl .source) (.inl .sink)} {u v : (graph n).Walk a b}
    (hu : u.IsSubwalk p) (hv : walkCost (cost C.weight) v < walkCost (cost C.weight) u) :
    C.P < walkCost (cost C.weight) p := by
  obtain ⟨q, r, rfl⟩ := hu
  refine (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg)
    ((q.append v).append r)).trans_lt ?_
  simp only [walkCost_append, add_lt_add_iff_left, add_lt_add_iff_right, hv]

theorem switch_cost_gt (hl : Wedge C j.castSucc s) (hr : Wedge C j.succ s)
    (p : (graph n).Path (.inl .source) (.inl .sink))
    (hj : Sum.inr (.rung j) ∈ p.val.support) : C.P < walkCost (cost C.weight) p.val := by
  obtain ⟨a, b, m, hab, _, hc, hm⟩ := switch_subwalk p hj
  by_cases ha : a = s
  ·
    subst a
    have hb := eq_opposite_of_ne hab
    subst b
    obtain ⟨v, hv⟩ := hr.cheaper_via_exit
    erw [← Walk.append_assoc] at hm
    refine P_lt_of_cheaper_subwalk (v := v) ((Walk.isSubwalk_of_append_right rfl).trans hm) ?_
    erw [walkCost_append, hc, walkCost_step]
    exact hv
  ·
    have hb : b = s := (eq_opposite_of_ne hab).trans (eq_opposite_of_ne ha).symm
    have ha' := eq_opposite_of_ne (Ne.symm ha)
    subst b a
    obtain ⟨v, hv⟩ := hl.cheaper_via_entrance
    refine P_lt_of_cheaper_subwalk (v := v) ((Walk.isSubwalk_of_append_left rfl).trans hm) ?_
    erw [walkCost_append, walkCost_step, hc]
    exact hv

theorem not_critical_of_adjacent_wedges (hl : Wedge C j.castSucc s) (hr : Wedge C j.succ s) :
    ¬Critical C.weight (.rung j) := by
  rintro ⟨p, hp, hj⟩
  exact (switch_cost_gt hl hr p hj).ne hp.symm

namespace RadialCompetitor

variable {x : ℝ} (h : RadialCompetitor C j x A)
include h

theorem not_critical : ¬Critical A.weight (.rung j) :=
  not_critical_of_adjacent_wedges h.wedges.1 h.wedges.2

theorem shortest_same_side (p : (graph n).Path (.inl .source) (.inl .sink))
    (hp : walkCost (cost A.weight) p.val = A.P) :
    ∃ s, (railPair j s).IsSubwalk p.val :=
  same_side_of_avoids p j fun hj => h.not_critical ⟨p, hp, hj⟩

theorem walkCost_change (p : (graph n).Path (.inl .source) (.inl .sink))
    (hs : (railPair j s).IsSubwalk p.val) :
    walkCost (cost A.weight) p.val - walkCost (cost C.weight) p.val =
      (A.rail j.castSucc s + A.rail j.succ s) - (C.rail j.castSucc s + C.rail j.succ s) :=
  walkCost_sub_of_railPair h.weight_eq p hs

theorem P_le_of_lower_pair_le
    (hinc : C.rail j.castSucc lower + C.rail j.succ lower ≤
      A.rail j.castSucc lower + A.rail j.succ lower) : C.P ≤ A.P := by
  obtain ⟨p, hp⟩ := exists_shortest _ A.weight_nonneg
  obtain ⟨s, hs⟩ := h.shortest_same_side p hp
  refine (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p.val).trans ?_
  rw [DiskChain.P, ← hp, ← sub_nonneg, h.walkCost_change p hs]
  cases s with
  | upper => simp [h.upper_rail]
  | lower => exact sub_nonneg.mpr hinc

end RadialCompetitor

end DelaunayChains.SaturatedGates
