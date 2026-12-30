import DelaunayChains.IntegerCoordinates.BoundaryOrientation
import DelaunayChains.IntegerCoordinates.ExteriorFaces

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {X : Finset Pt} {a b c : Option X} {u v : X} {f : Triangle ⊕ Sym2 X}

def FaceOrientation : Option X → Option X → Option X → Prop
  | some u, some v, some w => 0 < edgeDet u.val v.val w.val
  | some v, some u, none
  | some u, none, some v
  | none, some v, some u => CCWStep u v
  | _, _, _ => False

theorem FaceOrientation.cyclic (h : FaceOrientation a b c) : FaceOrientation b c a := by
  cases a <;> cases b <;> cases c <;> try exact h
  simp only [FaceOrientation] at h ⊢
  rwa [edgeDet_cyclic] at h

theorem FaceOrientation.not_reverse (DX : DelaunayTriangulation X)
    (h : FaceOrientation a b c) : ¬ FaceOrientation b a c := by
  cases a <;> cases b <;> cases c <;> simp only [FaceOrientation] at h ⊢
  all_goals try exact CCWStep.not_reverse DX h
  rw [edgeDet_swap, neg_apply, neg_pos]
  exact h.not_gt

structure OrientedFace (DX : DelaunayTriangulation X) (f : Triangle ⊕ Sym2 X)
    (a b c : Option X) : Prop where
  ne : a ≠ b
  incidence : f ∈ exteriorEdgeFaces DX a b
  third : c ∈ exteriorFaceVertices f ∧ c ≠ a ∧ c ≠ b
  orientation : FaceOrientation a b c

namespace OrientedFace
variable {DX : DelaunayTriangulation X}

theorem cyclic (h : OrientedFace DX f a b c) : OrientedFace DX f b c a := by
  obtain ⟨hf, ha, hb⟩ := mem_filter.mp h.incidence
  exact ⟨h.third.2.2.symm, mem_filter.mpr ⟨hf, hb, h.third.1⟩,
    ⟨ha, h.ne, h.third.2.1.symm⟩, h.orientation.cyclic⟩

theorem adj (h : OrientedFace DX f a b c) : (exteriorGraph DX).Adj a b :=
  (exteriorGraph_adj_iff DX).mpr ⟨h.ne, f, mem_filter.mp h.incidence⟩

theorem vertices (h : OrientedFace DX f a b c) : exteriorFaceVertices f = {a, b, c} := by
  obtain ⟨hf, ha, hb⟩ := mem_filter.mp h.incidence
  symm
  refine eq_of_subset_of_card_le (insert_subset ha (insert_subset hb
    (singleton_subset_iff.mpr h.third.1))) ?_
  rw [card_exteriorFaceVertices DX hf, card_triple_eq_three_iff.mpr
    ⟨h.ne, h.third.2.1.symm, h.third.2.2.symm⟩]

theorem not_reverse (h : OrientedFace DX f a b c) {d : Option X} :
    ¬ OrientedFace DX f b a d := by
  intro hr
  have he : d = c := (existsUnique_exterior_third DX h.ne h.incidence).unique
    ⟨hr.third.1, hr.third.2.2, hr.third.2.1⟩ h.third
  exact FaceOrientation.not_reverse DX h.orientation (he ▸ hr.orientation)

end OrientedFace

variable (DX : DelaunayTriangulation X) {T : Triangle} {e : Sym2 X}

theorem orientedFace_inl_iff :
    (∃ c, OrientedFace DX (.inl T) (some u) (some v) c) ↔
      T ∈ edgeFaces DX s(u, v) ∧ MeetsSide (edgeForm u.val v.val) u.val T.region := by
  constructor
  · rintro ⟨(_ | w), h⟩
    · exact (none_notMem_exteriorFaceVertices_inl h.third.1).elim
    have hi := h.incidence
    rw [exteriorEdgeFaces_some_some DX (fun he => h.ne (congrArg some he)), inl_mem_disjSum] at hi
    exact ⟨hi, w.val, T.vertex_mem_region (some_mem_exteriorFaceVertices_inl.mp h.third.1),
      sub_pos.mp h.orientation⟩
  rintro ⟨ht, hm⟩
  obtain ⟨hT, huv, hu, hv⟩ := (mem_edgeFaces DX).mp ht
  obtain ⟨w, hw⟩ := third_vertex (Subtype.coe_ne_coe.mpr huv) hu hv
  have hp := (meetsSide_triangle_iff hw (edgeForm_eq u.val v.val)).mp hm
  have hwT : w ∈ T.vertices := show w ∈ (T.vertices : Set Pt) by simp [hw]
  have hwu := ne_of_apply_ne _ hp.ne'
  have hwv := ne_of_apply_ne _ ((edgeForm_eq u.val v.val).trans_lt hp).ne'
  refine ⟨some ⟨w, DX.vertices_subset T hT hwT⟩, mt Option.some.inj huv, ?_,
    ⟨some_mem_exteriorFaceVertices_inl.mpr hwT,
      mt Option.some.inj (Subtype.coe_ne_coe.mp hwu),
      mt Option.some.inj (Subtype.coe_ne_coe.mp hwv)⟩, sub_pos.mpr hp⟩
  rw [exteriorEdgeFaces_some_some DX huv, inl_mem_disjSum]
  exact ht

theorem orientedFace_apex_iff :
    OrientedFace DX f (some v) (some u) none ↔ f = .inr s(v, u) ∧ CCWStep u v := by
  constructor
  · intro h
    rcases f with T | e
    · exact (none_notMem_exteriorFaceVertices_inl h.third.1).elim
    have hi := h.incidence
    rw [exteriorEdgeFaces_some_some DX (fun he => h.ne (congrArg some he)),
      inr_mem_disjSum, mem_filter] at hi
    exact ⟨congrArg Sum.inr hi.2, h.orientation⟩
  rintro ⟨rfl, h⟩
  have hne := Subtype.coe_ne_coe.mp h.1.symm.ne
  refine ⟨mt Option.some.inj hne, ?_, ⟨none_mem_exteriorFaceVertices_inr, by simp, by simp⟩, h⟩
  rw [exteriorEdgeFaces_some_some DX hne, inr_mem_disjSum, mem_filter]
  exact ⟨mem_boundaryEdges.mpr h.1.symm, rfl⟩

theorem orientedFace_inr_iff :
    (∃ c, OrientedFace DX (.inr e) (some u) (some v) c) ↔ e = s(u, v) ∧ CCWStep v u := by
  constructor
  · rintro ⟨c, h⟩
    have he : c = none := (existsUnique_exterior_third DX h.ne h.incidence).unique h.third
      ⟨none_mem_exteriorFaceVertices_inr, by simp, by simp⟩
    subst c
    simpa only [Sum.inr.injEq] using (orientedFace_apex_iff DX).mp h
  rintro ⟨rfl, h⟩
  exact ⟨none, (orientedFace_apex_iff DX).mpr ⟨rfl, h⟩⟩

end DelaunayChains.IntegerCoordinates
