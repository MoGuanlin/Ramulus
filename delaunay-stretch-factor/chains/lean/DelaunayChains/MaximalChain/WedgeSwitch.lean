module

public import DelaunayChains.MaximalChain.RadialRails
public import DelaunayChains.MaximalChain.RailBalance
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n : ℕ} (C : DiskChain n) (k : Fin n)

theorem two_rail_walk (s t r : Side) :
    ∃ w : (graph n).Walk (.inl (tag k.castSucc.castSucc s)) (.inl (tag k.succ.succ t)),
      walkCost (cost C.weight) w =
        dist (C.pos (tag k.castSucc.castSucc s)) (C.pos (tag k.castSucc.castSucc r)) +
        C.rail k.castSucc r + C.rail k.succ r +
        dist (C.pos (tag k.succ.succ r)) (C.pos (tag k.succ.succ t)) := by
  obtain ⟨u, hu⟩ := switch_walk _ _ C k.castSucc.castSucc ⟨le_rfl, le_rfl⟩ s r
  obtain ⟨v, hv⟩ := switch_walk _ _ C k.succ.succ ⟨le_rfl, le_rfl⟩ r t
  let rails := (step (.rail k.castSucc r)).append (step (.rail k.succ r))
  refine ⟨((u.mapLe (stripGraph_le_graph ..)).append rails).append
    (v.mapLe (stripGraph_le_graph ..)), ?_⟩
  erw [walkCost_append, walkCost_append, walkCost_mapLe, walkCost_mapLe, hu, hv,
    walkCost_append, walkCost_step, walkCost_step, ← add_assoc]
  rfl

variable (p : (graph n).Path (.inl .source) (.inl .sink))

theorem path_cost_of_switch (hm : Sum.inr (.rung k) ∈ p.val.support) :
    ∃ (u : (graph n).Walk (.inl .source) (.inl (tag k.castSucc.castSucc (pathSide p k.castSucc))))
      (v : (graph n).Walk (.inl (tag k.succ.succ (pathSide p k.succ))) (.inl .sink)),
      walkCost (cost C.weight) p.val = walkCost (cost C.weight) u +
        (C.rail k.castSucc (pathSide p k.castSucc) + C.g k.castSucc.succ +
          C.rail k.succ (pathSide p k.succ)) + walkCost (cost C.weight) v := by
  obtain ⟨q, v, he⟩ := path_forward p k.succ
  have hq : q.IsPath := by
    have hp := p.property
    rw [he] at hp
    have hnd := hp.of_append_left.support_nodup
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hnd
    exact (SimpleGraph.Walk.isPath_def q).mpr hnd
  obtain ⟨s, u, hs, hc⟩ := prefix_path_cost_with_rail C k.castSucc (pathSide p k.succ) ⟨q, hq⟩
  have hside : pathSide p k.castSucc = s := by
    apply (path_rail_iff ..).mp
    erw [he, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_mapLe_eq_support]
    exact .inl hs
  subst s
  have hg : dist (C.pos (tag k.castSucc.succ (pathSide p k.castSucc)))
      (C.pos (tag k.castSucc.succ (pathSide p k.succ))) = C.g k.castSucc.succ := by
    have hne := (path_rung_iff p k).mp hm
    cases hl : pathSide p k.castSucc <;> cases hr : pathSide p k.succ <;>
      simp [hl, hr, DiskChain.g, dist_comm] at hne ⊢
  refine ⟨u.mapLe (stripGraph_le_graph ..), v, ?_⟩
  erw [he, walkCost_append, walkCost_mapLe, walkCost_append, walkCost_step,
    walkCost_mapLe, hc, hg, DiskChain.weight]
  simp only [add_assoc]
  rfl

variable {C k}

theorem exit_gate_lt_of_upper_zero {i : Fin (n + 1)} (hz : C.rail i upper = 0) :
    C.g i.succ < C.g i.castSucc + C.rail i lower := by
  have hp : 0 < C.rail i lower :=
    lt_of_le_of_ne (C.weight_nonneg (.rail i lower)) fun he =>
      not_both_rails_zero C i ⟨hz, he.symm⟩
  unfold DiskChain.g
  refine (dist_triangle _ (C.pos (tag i.castSucc lower)) _).trans_lt ?_
  rw [← (C.rail_eq_zero_iff i upper).mp hz]
  exact add_lt_add_of_le_of_lt le_rfl (dist_lt_rail hp)

theorem exists_shorter_of_switch (hl : C.rail k.castSucc upper = 0)
    (hr : C.rail k.succ upper = 0) (hm : Sum.inr (.rung k) ∈ p.val.support) :
    ∃ w : (graph n).Walk (.inl .source) (.inl .sink),
      walkCost (cost C.weight) w < walkCost (cost C.weight) p.val := by
  obtain ⟨u, v, hp⟩ := path_cost_of_switch C k p hm
  obtain ⟨w, hw⟩ := two_rail_walk C k (pathSide p k.castSucc) (pathSide p k.succ) upper
  refine ⟨(u.append w).append v, ?_⟩
  rw [walkCost_append, walkCost_append, hp, hw]
  refine add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl ?_) le_rfl
  have hne := (path_rung_iff p k).mp hm
  cases hs : pathSide p k.castSucc <;> cases ht : pathSide p k.succ <;>
    simp [hs, ht, hl, hr] at hne ⊢
  · exact exit_gate_lt_of_upper_zero hr
  · rw [dist_comm, add_comm (C.rail k.castSucc lower)]
    exact gate_lt_of_rail_zero hl

namespace AdjacentWedges

def lowerSum (C : DiskChain (n + 2)) (j : Fin n) : ℝ :=
  C.rail j.castSucc.succ.castSucc lower + C.rail j.castSucc.succ.succ lower

variable {C : DiskChain (n + 2)} {j : Fin n} (h : AdjacentWedges C j)
include h

theorem not_critical_middle : ¬ Critical C.weight (.rung j.castSucc.succ) := by
  rintro ⟨p, hp, hm⟩
  obtain ⟨hl, hr⟩ := (adjacentWedges_iff C j).mp h
  obtain ⟨w, hw⟩ := exists_shorter_of_switch p hl hr hm
  exact (hw.trans_eq hp).not_ge (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) w)

theorem pathSide_eq (p : (graph (n + 2)).Path (.inl .source) (.inl .sink))
    (hp : walkCost (cost C.weight) p.val = C.P) :
    pathSide p j.castSucc.succ.castSucc = pathSide p j.castSucc.succ.succ := by
  by_contra hne
  exact h.not_critical_middle ((critical_rung_iff ..).mpr ⟨p, hp, hne⟩)

namespace RadialCompetitor

variable {h} {t : ℝ} {D : DiskChain (n + 2)} (hd : h.RadialCompetitor t D)
include hd

theorem pathSide_eq (p : (graph (n + 2)).Path (.inl .source) (.inl .sink))
    (hp : walkCost (cost D.weight) p.val = D.P) :
    pathSide p j.castSucc.succ.castSucc = pathSide p j.castSucc.succ.succ :=
  hd.wedges.pathSide_eq p hp

theorem walkCost_sub_eq (p : (graph (n + 2)).Path (.inl .source) (.inl .sink))
    (hp : walkCost (cost D.weight) p.val = D.P) :
    walkCost (cost D.weight) p.val - walkCost (cost C.weight) p.val =
      if pathSide p j.castSucc.succ.castSucc = lower then lowerSum D j - lowerSum C j else 0 := by
  have hs := hd.pathSide_eq p hp
  let F : Finset (Edge (n + 2)) :=
    {.rail j.castSucc.succ.castSucc lower, .rail j.castSucc.succ.succ lower}
  have hf (e) (he : e ∈ pathEdges p.val) (hn : e ∉ F) : D.weight e = C.weight e := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    refine hd.weight_eq ?_ hn.1 hn.2
    rintro rfl
    exact ((path_rung_iff ..).mp ((mem_pathEdges _).mp he)) hs
  rw [walkCost_sub_eq_sum_of_fixed p F hf]
  unfold F
  rw [Finset.sum_insert (by simp [j.castSucc.castSucc_lt_succ.ne]), Finset.sum_singleton]
  simp only [mem_pathEdges, path_rail_iff, ← hs, DiskChain.weight, ite_add_ite, add_zero,
    lowerSum, sub_add_sub_comm]

theorem P_le_of_lowerSum_le (hle : lowerSum C j ≤ lowerSum D j) : C.P ≤ D.P := by
  obtain ⟨p, hp⟩ := Ladder.exists_shortest D.weight D.weight_nonneg
  have hc : walkCost (cost C.weight) p.val ≤ walkCost (cost D.weight) p.val := by
    rw [← sub_nonneg, hd.walkCost_sub_eq p hp]
    split
    · exact sub_nonneg.mpr hle
    · exact le_rfl
  exact (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p.val).trans (hc.trans_eq hp)

end RadialCompetitor
end AdjacentWedges

end DelaunayChains.MaximalChain
