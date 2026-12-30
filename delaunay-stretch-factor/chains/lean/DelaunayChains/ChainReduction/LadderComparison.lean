module

public import DelaunayChains.ChainReduction.ArcEdges

@[expose] public noncomputable section

namespace DelaunayChains
open Ladder Side

variable {S : Finset Pt} {n : ℕ}

theorem abs_d_D_sub_le (D : DelaunayTriangulation S) (z a b : S) :
    |d_D D z a - d_D D z b| ≤ d_D D a b := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨by rw [d_D_comm D a b]; exact d_D_triangle D z b a, d_D_triangle D z a b⟩

theorem Ladder.walk_induction {b : Tag n}
    {motive : ∀ a : Tag n, (graph n).Walk (.inl a) (.inl b) → Prop}
    {a : Tag n} (p : (graph n).Walk (.inl a) (.inl b))
    (nil : motive b .nil)
    (cons : ∀ (a : Tag n) (e : Edge n) (c : Tag n)
      (ha : (graph n).Adj (.inl a) (.inr e)) (hc : (graph n).Adj (.inr e) (.inl c))
      (q : (graph n).Walk (.inl c) (.inl b)), motive c q → motive a (.cons ha (.cons hc q))) :
    motive a p := by
  induction hp : p.length using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    cases p with
    | nil => exact nil
    | @cons _ z _ ha p =>
      cases z with
      | inl _ => cases ha
      | inr e =>
        cases p with
        | @cons _ z _ hc q =>
          cases z with
          | inr _ => cases hc
          | inl c =>
            exact cons a e c ha hc q (ih q.length (by simp [← hp]) q rfl)

namespace DelaunayTriangulation

variable {D : DelaunayTriangulation S} {u v : S}

namespace SegmentOrder

variable (C : D.SegmentOrder u v n)
  (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)

theorem d_D_eq_rung (j : Fin n) :
    d_D D (C.site (.gate j upper)) (C.site (.gate j lower)) =
      (C.chain hu hv hx).weight (.rung j) := by
  rw [d_D_of_adj D _ _ (C.gate_adj j), DiskChain.weight, DiskChain.g, tag_gate, tag_gate]
  rfl

theorem d_D_le_weight (e : Edge n) :
    d_D D (C.site e.left) (C.site e.right) ≤ (C.chain hu hv hx).weight e := by
  cases e with
  | rail i s => exact C.d_D_le_rail hu hv hx i s
  | rung j => exact (C.d_D_eq_rung hu hv hx j).le

theorem d_D_le_P : d_D D u v ≤ (C.chain hu hv hx).P := by
  have h := Ladder.label_le_P _ (C.chain hu hv hx).weight_nonneg
    (fun a => d_D D u (C.site a))
    (fun e => (abs_d_D_sub_le D u _ _).trans (C.d_D_le_weight hu hv hx e))
  simpa only [DiskChain.P, site_source, site_sink, d_D_self, sub_zero] using h

def IsReplacementEdge (e : Edge n) (a b : S) : Prop :=
  match e with
  | .rail i s => (C.disk i).IsFaceEdge S a.val b.val ∧
      0 ≤ s.height a.val ∧ 0 ≤ s.height b.val
  | .rung j => (a = C.site (.gate j upper) ∧ b = C.site (.gate j lower)) ∨
      (a = C.site (.gate j lower) ∧ b = C.site (.gate j upper))

theorem IsReplacementEdge.symm {C : D.SegmentOrder u v n} {e : Edge n} {a b : S}
    (h : C.IsReplacementEdge e a b) : C.IsReplacementEdge e b a := by
  cases e with
  | rail i s => exact ⟨h.1.symm, h.2.2, h.2.1⟩
  | rung j => exact (Or.symm h).imp And.symm And.symm

theorem IsReplacementEdge.isFaceEdge {C : D.SegmentOrder u v n} {e : Edge n} {a b : S}
    (h : C.IsReplacementEdge e a b) : ∃ i, (C.disk i).IsFaceEdge S a.val b.val := by
  cases e with
  | rail i s => exact ⟨i, h.1⟩
  | rung j =>
    refine ⟨j.castSucc, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (C.gate j).left
    · exact (C.gate j).left.symm

theorem exists_edge_walk (e : Edge n) :
    ∃ p : D.graph.Walk (C.site e.left) (C.site e.right),
      (∀ d ∈ p.darts, C.IsReplacementEdge e d.fst d.snd) ∧
      walkCost dist p ≤ (C.chain hu hv hx).weight e := by
  cases e with
  | rail i s =>
    obtain ⟨p, hsites, hsteps, hp⟩ := C.exists_rail_path hu hv hx i s
    refine ⟨p.val, fun d hd => ?_, hp⟩
    exact ⟨(hsteps d hd).1,
      ((hsites _).mp (p.val.dart_fst_mem_support_of_mem_darts hd)).2,
      ((hsites _).mp (p.val.dart_snd_mem_support_of_mem_darts hd)).2⟩
  | rung j =>
    simp only [Edge.left, Edge.right]
    refine ⟨.cons (C.gate_adj j) .nil, fun d hd => ?_, ?_⟩
    · rw [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hd
      subst d
      exact Or.inl ⟨rfl, rfl⟩
    · rw [walkCost_cons, walkCost_nil, add_zero, ← C.d_D_eq_rung hu hv hx,
        d_D_of_adj D _ _ (C.gate_adj j)]

theorem exists_step_walk {a c : Tag n} {e : Edge n}
    (ha : (Ladder.graph n).Adj (.inl a) (.inr e))
    (hc : (Ladder.graph n).Adj (.inr e) (.inl c)) :
    ∃ p : D.graph.Walk (C.site a) (C.site c),
      (∀ d ∈ p.darts, C.IsReplacementEdge e d.fst d.snd) ∧
      walkCost dist p ≤ (C.chain hu hv hx).weight e := by
  obtain ⟨p, hsteps, hp⟩ := C.exists_edge_walk hu hv hx e
  have hw := (C.chain hu hv hx).weight_nonneg e
  obtain rfl | rfl := ha <;> obtain rfl | rfl := hc
  · exact ⟨.nil, by simp, hw⟩
  · exact ⟨p, hsteps, hp⟩
  · refine ⟨p.reverse, fun d hd => ?_, ?_⟩
    · exact (hsteps d.symm (SimpleGraph.Walk.mem_darts_reverse.mp hd)).symm
    · rwa [walkCost_reverse dist dist_comm]
  · exact ⟨.nil, by simp, hw⟩

theorem exists_walk_replacement {a b : Tag n} (p : (Ladder.graph n).Walk (.inl a) (.inl b)) :
    ∃ q : D.graph.Walk (C.site a) (C.site b),
      (∀ d ∈ q.darts, ∃ e, Sum.inr e ∈ p.support ∧ C.IsReplacementEdge e d.fst d.snd) ∧
      walkCost dist q ≤ walkCost (cost (C.chain hu hv hx).weight) p := by
  induction p using Ladder.walk_induction with
  | nil => exact ⟨.nil, by simp, le_rfl⟩
  | cons a e c ha hc p ih =>
    obtain ⟨q, hq, hcost⟩ := ih
    obtain ⟨r, hr, hstep⟩ := C.exists_step_walk hu hv hx ha hc
    refine ⟨r.append q, fun d hd => ?_, ?_⟩
    · rw [SimpleGraph.Walk.darts_append, List.mem_append] at hd
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
      rcases hd with hd | hd
      · exact ⟨e, Or.inr (Or.inl rfl), hr d hd⟩
      · obtain ⟨e', he', hd'⟩ := hq d hd
        exact ⟨e', Or.inr (Or.inr he'), hd'⟩
    · rw [walkCost_append, walkCost_cons, walkCost_cons, ← add_assoc, cost, cost, add_halves]
      exact add_le_add hstep hcost

theorem exists_path_replacement {a b : Tag n} (p : (Ladder.graph n).Walk (.inl a) (.inl b)) :
    ∃ q : D.graph.Path (C.site a) (C.site b),
      (∀ d ∈ q.val.darts, ∃ e, Sum.inr e ∈ p.support ∧ C.IsReplacementEdge e d.fst d.snd) ∧
      walkCost dist q.val ≤ walkCost (cost (C.chain hu hv hx).weight) p := by
  classical
  obtain ⟨q, hq, hcost⟩ := C.exists_walk_replacement hu hv hx p
  exact ⟨q.toPath, fun d hd => hq d (q.darts_bypass_subset_darts hd),
    (walkCost_bypass_le dist (fun _ _ => dist_nonneg) q).trans hcost⟩

theorem exists_face_path_le_P :
    ∃ q : D.graph.Path u v,
      (∀ d ∈ q.val.darts, ∃ i, (C.disk i).IsFaceEdge S d.fst.val d.snd.val) ∧
      walkCost dist q.val ≤ (C.chain hu hv hx).P := by
  obtain ⟨p, hp⟩ := Ladder.exists_shortest _ (C.chain hu hv hx).weight_nonneg
  obtain ⟨q, hq, hcost⟩ := C.exists_path_replacement hu hv hx p.val
  refine ⟨q, fun d hd => ?_, hcost.trans_eq hp⟩
  obtain ⟨_, _, he⟩ := hq d hd
  exact he.isFaceEdge

end SegmentOrder

variable (D : DelaunayTriangulation S)

theorem d_D_le_of_aligned_nonadj {U : ℝ} (hU : ChainInequality U)
    (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) (hn : ¬D.graph.Adj u v) :
    d_D D u v ≤ U * dist u v := by
  have huv : u ≠ v := fun he => hx.ne (congrArg (fun p : S => x p.val) he)
  obtain ⟨n, ⟨C⟩⟩ := D.segment_decomposition huv hs hn
  exact (C.d_D_le_P hu hv hx).trans (hU n (C.chain hu hv hx))

end DelaunayTriangulation
end DelaunayChains
