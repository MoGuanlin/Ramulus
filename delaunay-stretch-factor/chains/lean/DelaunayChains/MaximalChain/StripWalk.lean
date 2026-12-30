module

public import DelaunayChains.MaximalChain.CutEstimate
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder

variable {n : ℕ} {p j q : Fin (n + 2)}

theorem stripGraph_mono {p' q' : Fin (n + 2)} (hp : p' ≤ p) (hq : q ≤ q') :
    stripGraph p q ≤ stripGraph p' q' := by
  have inc (e : Edge n) (h : inStrip p q e) : inStrip p' q' e := by
    cases e <;> exact ⟨hp.trans h.1, h.2.trans hq⟩
  rintro (a | e) (b | f) h
  · cases h
  · exact ⟨inc f h.1, h.2⟩
  · exact ⟨inc e h.1, h.2⟩
  · cases h

theorem walkCost_mapLe {V : Type*} {G H : SimpleGraph V} {a b : V}
    (w : V → V → ℝ) (h : G ≤ H) (u : G.Walk a b) :
    walkCost w (u.mapLe h) = walkCost w u := by
  simp only [walkCost, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.darts_map, List.map_map]
  rfl

theorem strip_rail_reachable (s : Side) (hpq : p ≤ q) :
    (stripGraph p q).Reachable (.inl (tag p s)) (.inl (tag q s)) := by
  induction q using Fin.induction with
  | zero =>
    obtain rfl : p = 0 := hpq.antisymm (Fin.zero_le _)
    exact .rfl
  | succ i ih =>
    rcases hpq.eq_or_lt with rfl | h
    · exact .rfl
    have hi := Fin.le_castSucc_iff.mpr h
    exact ((ih hi).mono (stripGraph_mono le_rfl i.castSucc_lt_succ.le)).trans
      (stripStep p i.succ (.rail i s) ⟨hi, le_rfl⟩).reachable

variable (C : DiskChain n) (s r t : Side)

theorem exists_shortest_strip (hpq : p ≤ q) :
    ∃ u : (stripGraph p q).Path (.inl (tag p s)) (.inl (tag q t)),
      walkCost (cost C.weight) u.val = stripDist p q C s t := by
  obtain ⟨v, _⟩ := switch_walk p q C q ⟨hpq, le_rfl⟩ s t
  exact exists_shortest_path _ (cost_nonneg _ C.weight_nonneg)
    ((strip_rail_reachable s hpq).trans v.reachable)

theorem stripDist_triangle (hpj : p ≤ j) (hjq : j ≤ q) :
    stripDist p q C s t ≤ stripDist p j C s r + stripDist j q C r t := by
  obtain ⟨u, hu⟩ := exists_shortest_strip C s r hpj
  obtain ⟨v, hv⟩ := exists_shortest_strip C r t hjq
  refine (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg)
    ((u.val.mapLe (stripGraph_mono le_rfl hjq)).append
      (v.val.mapLe (stripGraph_mono hpj le_rfl)))).trans_eq ?_
  rw [walkCost_append, walkCost_mapLe, walkCost_mapLe, hu, hv]

theorem stripDist_full : stripDist 0 (Fin.last (n + 1)) C s t = C.P := by
  have allEdges (e : Edge n) : inStrip 0 (Fin.last (n + 1)) e := by
    cases e <;> exact ⟨Fin.zero_le _, Fin.le_last _⟩
  have full : stripGraph 0 (Fin.last (n + 1)) = graph n := by
    ext (a | e) (b | f) <;> simp [stripGraph, graph, allEdges]
  rw [stripDist, full, tag_zero, tag_last]
  rfl

end DelaunayChains.MaximalChain
