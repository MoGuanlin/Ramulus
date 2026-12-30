module

public import DelaunayChains.MaximalChain.PrefixPaths
public import DelaunayChains.MaximalChain.RailUsage

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n k : ℕ} (C : DiskChain n) (l : Fin (n + 2)) {i : Fin (n + 1)} (s : Side)

def prefixDist : ℝ := stripDist 0 l C upper s

@[simp] theorem prefixDist_zero : prefixDist C 0 s = 0 := by
  obtain ⟨p, hp⟩ := exists_shortest_strip C upper s (le_refl 0)
  have hnil := SimpleGraph.Walk.isPath_iff_nil.mp p.property
  exact hp.symm.trans (by erw [hnil.eq_nil, walkCost_nil])

@[simp] theorem prefixDist_last : prefixDist C (Fin.last (n + 1)) s = C.P :=
  stripDist_full C upper s

theorem dist_tag_opposite :
    dist (C.pos (tag l s)) (C.pos (tag l (oppositeSide s))) = C.g l := by
  cases s
  · rfl
  · exact dist_comm _ _

theorem prefixDist_le_switch :
    prefixDist C l s ≤ prefixDist C l (oppositeSide s) + C.g l := by
  obtain ⟨u, hu⟩ := exists_shortest_strip C upper (oppositeSide s) (Fin.zero_le l)
  obtain ⟨v, hv⟩ := switch_walk 0 l C l ⟨Fin.zero_le _, le_rfl⟩ (oppositeSide s) s
  refine (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) (u.val.append v)).trans_eq ?_
  rw [walkCost_append, hu, hv, dist_comm, dist_tag_opposite]
  rfl

variable {s}

def extendPrefix
    (u : (stripGraph 0 i.castSucc).Walk (.inl .source) (.inl (tag i.castSucc s))) :
    (stripGraph 0 i.succ).Walk (.inl .source) (.inl (tag i.succ s)) :=
  (u.mapLe (stripGraph_mono le_rfl i.castSucc_lt_succ.le)).append
    (stripStep 0 i.succ (.rail i s) ⟨Fin.zero_le _, le_rfl⟩)

theorem walkCost_extendPrefix
    (u : (stripGraph 0 i.castSucc).Walk (.inl .source) (.inl (tag i.castSucc s))) :
    walkCost (cost C.weight) (extendPrefix u) = walkCost (cost C.weight) u + C.rail i s := by
  erw [extendPrefix, walkCost_append, walkCost_mapLe, stripStep_cost]
  rfl

variable (i s)

theorem prefixDist_le_rail :
    prefixDist C i.succ s ≤ prefixDist C i.castSucc s + C.rail i s := by
  obtain ⟨u, hu⟩ := exists_shortest_strip C upper s (Fin.zero_le i.castSucc)
  refine (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) (extendPrefix u.val)).trans_eq ?_
  erw [walkCost_extendPrefix, hu]
  rfl

theorem prefixDist_succ :
    prefixDist C i.succ s = min (prefixDist C i.castSucc s + C.rail i s)
      (prefixDist C i.castSucc (oppositeSide s) + C.rail i (oppositeSide s) + C.g i.succ) := by
  refine le_antisymm (le_min (prefixDist_le_rail C i s)
    ((prefixDist_le_switch C i.succ s).trans
      (add_le_add (prefixDist_le_rail C i (oppositeSide s)) le_rfl))) ?_
  obtain ⟨p, hp⟩ := exists_shortest_strip C upper s (Fin.zero_le i.succ)
  obtain ⟨t, u, hu⟩ := prefix_path_cost C i s p
  have hle : prefixDist C i.castSucc t ≤ walkCost (cost C.weight) u :=
    pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) u
  have he : prefixDist C i.succ s = _ := hp.symm.trans hu
  rw [he]
  rcases show t = s ∨ t = oppositeSide s by cases s <;> cases t <;> simp [oppositeSide] with
    rfl | rfl
  · rw [dist_self, add_zero]
    exact (min_le_left _ _).trans (add_le_add hle le_rfl)
  · rw [dist_comm, dist_tag_opposite]
    exact (min_le_right _ _).trans (add_le_add (add_le_add hle le_rfl) le_rfl)

theorem prefixDist_one (A : DiskChain 0) (s : Side) :
    prefixDist A (Fin.last 1) s = min (A.rail 0 upper) (A.rail 0 lower) := by
  have h := prefixDist_succ A (Fin.last 0) upper
  rw [Fin.succ_last, Fin.last_zero, Fin.castSucc_zero, prefixDist_zero, prefixDist_zero,
    prefixDist_last, A.g_last] at h
  rw [prefixDist_last]
  simpa only [zero_add, add_zero, oppositeSide] using h

theorem prefixDist_eq_of_shortest
    (u : (stripGraph 0 l).Walk (.inl .source) (.inl (tag l s)))
    (v : (graph n).Walk (.inl (tag l s)) (.inl .sink))
    (h : walkCost (cost C.weight) u + walkCost (cost C.weight) v = C.P) :
    prefixDist C l s = walkCost (cost C.weight) u := by
  refine le_antisymm (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) u) ?_
  obtain ⟨p, hp⟩ := exists_shortest_strip C upper s (Fin.zero_le l)
  have hle : C.P ≤ walkCost (cost C.weight)
      ((p.val.mapLe (stripGraph_le_graph ..)).append v) :=
    pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) _
  rw [← h, walkCost_append, walkCost_mapLe, hp] at hle
  exact le_of_add_le_add_right hle

variable {C}

theorem prefixDist_succ_of_critical (hc : Critical C.weight (.rail i s)) :
    prefixDist C i.succ s = prefixDist C i.castSucc s + C.rail i s := by
  obtain ⟨p, hp, hs⟩ := hc
  obtain ⟨u, v, he⟩ := forward_rail p.val p.property i (Fin.zero_le _)
    (Fin.castSucc_lt_last i) s hs
  erw [he, walkCost_append, walkCost_mapLe] at hp
  have hbefore := prefixDist_eq_of_shortest C i.castSucc s u ((step (.rail i s)).append v) hp
  have hafter := prefixDist_eq_of_shortest C i.succ s (extendPrefix u) v (by
    rw [walkCost_extendPrefix, add_assoc]
    erw [walkCost_append, walkCost_step] at hp
    exact hp)
  rw [hbefore, hafter, walkCost_extendPrefix]

theorem prefixDist_succ_of_pos (hk : n + 1 ≤ k) (hmax : C.P = R_n k * C.L)
    (hp : 0 < C.rail i s) :
    prefixDist C i.succ s = prefixDist C i.castSucc s + C.rail i s :=
  prefixDist_succ_of_critical i s (critical_of_maximizer i s hk hmax hp)

end DelaunayChains.MaximalChain
