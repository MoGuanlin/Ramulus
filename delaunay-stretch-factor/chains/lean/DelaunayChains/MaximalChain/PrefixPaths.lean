module

public import DelaunayChains.MaximalChain.ForwardPaths
import DelaunayChains.ChainReduction.LadderComparison
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n : ℕ} {a b : Tag n} {i : Fin (n + 1)}

private theorem inStrip_of_mem_support {l : Fin (n + 2)}
    (p : (stripGraph 0 l).Walk (.inl a) (.inl b)) {e : Edge n}
    (he : Sum.inr e ∈ p.support) : inStrip 0 l e := by
  obtain ⟨_, q, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp he
  cases q with
  | @cons _ z _ h _ =>
    cases z with
    | inl _ => exact h.1
    | inr _ => cases h

variable (C : DiskChain n)

private theorem final_gate_cost (t : Side)
    (v : (graph n).Walk (.inl a) (.inl (tag i.succ t))) (hv : v.IsPath)
    (hl : tagLevel a = i.succ)
    (hr : ∀ k s, Sum.inr (.rail k s) ∈ v.support → k < i) :
    walkCost (cost C.weight) v = dist (C.pos a) (C.pos (tag i.succ t)) := by
  induction v using Ladder.walk_induction with
  | nil => simp
  | cons a e c ha hc q _ =>
    have hor := (path_step hv).1
    cases e with
    | rail k s =>
      have hk := Fin.succ_lt_succ_iff.mpr (hr k s (.tail _ (.head _)))
      rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp only [Edge.left, Edge.right, tagLevel_tag] at hl
      · exact ((k.castSucc_lt_succ.trans hk).ne hl).elim
      · exact (hk.ne hl).elim
    | rung j =>
      have hne : a ≠ tag i.succ t := fun h =>
        SimpleGraph.Walk.not_nil_cons (hv.nil_iff_eq.mpr (congrArg Sum.inl h))
      have he : c = tag i.succ t := by
        rw [← hl] at hne ⊢
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          cases t <;> simp [Edge.left, Edge.right, tagLevel] at hne ⊢
      have hg : C.weight (.rung j) = dist (C.pos a) (C.pos c) := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [DiskChain.weight, DiskChain.g, Edge.left, Edge.right, dist_comm]
      subst c
      have hnil := SimpleGraph.Walk.isPath_iff_nil.mp hv.of_cons.of_cons
      rw [hnil.eq_nil, walkCost_cons, walkCost_cons, walkCost_nil, add_zero,
        cost, cost, add_halves, hg]

theorem prefix_path_cost_with_rail (i : Fin (n + 1)) (t : Side)
    (p : (stripGraph 0 i.succ).Path (.inl .source) (.inl (tag i.succ t))) :
    ∃ (s : Side) (u : (stripGraph 0 i.castSucc).Walk (.inl .source) (.inl (tag i.castSucc s))),
      Sum.inr (.rail i s) ∈ p.val.support ∧
      walkCost (cost C.weight) p.val = walkCost (cost C.weight) u + C.rail i s +
        dist (C.pos (tag i.succ s)) (C.pos (tag i.succ t)) := by
  let w := p.val.mapLe (stripGraph_le_graph ..)
  have hw : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_mapLe_eq_support]
    exact p.property.support_nodup
  have ht : i.castSucc < tagLevel (tag i.succ t) := by
    rw [tagLevel_tag]
    exact i.castSucc_lt_succ
  have huniq := existsUnique_rail w hw i (Fin.zero_le _) ht
  obtain ⟨s, hs⟩ := huniq.exists
  obtain ⟨u, v, he⟩ := forward_rail w hw i (Fin.zero_le _) ht s hs
  have hpath := hw
  rw [he] at hpath
  have hv := hpath.of_append_right
  have hr (k : Fin (n + 1)) (r : Side) (hm : Sum.inr (.rail k r) ∈ v.support) : k < i := by
    have hmem : Sum.inr (.rail k r) ∈ w.support := by
      erw [he, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
      exact .inr (.inr hm)
    have hle : k.succ ≤ i.succ := by
      rw [SimpleGraph.Walk.support_mapLe_eq_support] at hmem
      exact (inStrip_of_mem_support p.val hmem).2
    apply lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hle)
    rintro rfl
    obtain rfl := huniq.unique hs hmem
    exact ((SimpleGraph.Walk.cons_isPath_iff ..).mp hv.of_cons).2 hm
  have hcost := final_gate_cost C t v hv.of_append_right (tagLevel_tag ..) hr
  have hwcost : walkCost (cost C.weight) w = walkCost (cost C.weight) p.val := walkCost_mapLe ..
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hs
  refine ⟨s, u, hs, ?_⟩
  erw [← hwcost, he, walkCost_append,
    walkCost_mapLe, walkCost_append, walkCost_step, hcost, ← add_assoc]
  rfl

theorem prefix_path_cost (i : Fin (n + 1)) (t : Side)
    (p : (stripGraph 0 i.succ).Path (.inl .source) (.inl (tag i.succ t))) :
    ∃ (s : Side) (u : (stripGraph 0 i.castSucc).Walk (.inl .source) (.inl (tag i.castSucc s))),
      walkCost (cost C.weight) p.val = walkCost (cost C.weight) u + C.rail i s +
        dist (C.pos (tag i.succ s)) (C.pos (tag i.succ t)) := by
  obtain ⟨s, u, -, hc⟩ := prefix_path_cost_with_rail C i t p
  exact ⟨s, u, hc⟩

end DelaunayChains.MaximalChain
