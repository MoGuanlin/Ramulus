import DelaunayChains.IntegerCoordinates.OrientedFaces

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {X : Finset Pt} (DX : DelaunayTriangulation X)
  {a b c : Option X} {u v : X} {f : Triangle ⊕ Sym2 X}

theorem existsUnique_orientedFace_some_some (huv : DX.graph.Adj u v) :
    ∃! f, ∃ c, OrientedFace DX f (some u) (some v) c := by
  have hn := edgeForm_ne_zero (Subtype.coe_ne_coe.mpr huv.ne)
  have he := edgeForm_eq u.val v.val
  by_cases hm : MeetsSide (edgeForm u.val v.val) u.val (convexHull ℝ (X : Set Pt))
  · obtain ⟨T, ht, huniq⟩ := existsUnique_edgeFace_onSide DX huv he hm
    refine ⟨.inl T, (orientedFace_inl_iff DX).mpr ht, ?_⟩
    rintro (U | e) h
    · exact congrArg Sum.inl (huniq U ((orientedFace_inl_iff DX).mp h))
    have hs := ((orientedFace_inr_iff DX).mp h).2.2
    exact ((not_meetsSide_iff hn).mpr hs hm).elim
  have hs := (not_meetsSide_iff hn).mp hm
  have hstep : BoundaryStep X u.val v.val :=
    ⟨Subtype.coe_ne_coe.mpr huv.ne, DX.disjoint_openSegment_sites_of_adj huv, _, hs, he⟩
  refine ⟨.inr s(u, v), (orientedFace_inr_iff DX).mpr ⟨rfl, hstep.symm, hs⟩, ?_⟩
  rintro (T | e) h
  · obtain ⟨ht, z, hz, hp⟩ := (orientedFace_inl_iff DX).mp h
    have hsub := DX.vertices_subset T ((mem_edgeFaces DX).mp ht).1
    exact (hm ⟨z, convexHull_mono (coe_subset.mpr hsub) hz, hp⟩).elim
  exact congrArg Sum.inr ((orientedFace_inr_iff DX).mp h).1

theorem existsUnique_orientedFace_some_none (hu : u.val ∈ hullSites X) :
    ∃! f, ∃ c, OrientedFace DX f (some u) none c := by
  obtain ⟨v, hv, huniq⟩ := (existsUnique_ccwSteps DX hu).1
  refine ⟨.inr s(v, u), ⟨some v, ((orientedFace_apex_iff DX).mpr ⟨rfl, hv⟩).cyclic⟩, ?_⟩
  rintro f ⟨(_ | w), h⟩
  · exact (h.cyclic.ne rfl).elim
  obtain ⟨rfl, hw⟩ := (orientedFace_apex_iff DX).mp h.cyclic.cyclic
  rw [huniq w hw]

theorem existsUnique_orientedFace_none_some (hu : u.val ∈ hullSites X) :
    ∃! f, ∃ c, OrientedFace DX f none (some u) c := by
  obtain ⟨v, hv, huniq⟩ := (existsUnique_ccwSteps DX hu).2
  refine ⟨.inr s(u, v), ⟨some v, ((orientedFace_apex_iff DX).mpr ⟨rfl, hv⟩).cyclic.cyclic⟩, ?_⟩
  rintro f ⟨(_ | w), h⟩
  · exact (h.third.2.1 rfl).elim
  obtain ⟨rfl, hw⟩ := (orientedFace_apex_iff DX).mp h.cyclic
  rw [huniq w hw]

theorem existsUnique_orientedFace (hab : (exteriorGraph DX).Adj a b) :
    ∃! f, ∃ c, OrientedFace DX f a b c := by
  cases a <;> cases b
  · exact (hab.ne rfl).elim
  · exact existsUnique_orientedFace_none_some DX hab
  · exact existsUnique_orientedFace_some_none DX hab
  exact existsUnique_orientedFace_some_some DX hab

theorem existsUnique_oriented_third (hab : (exteriorGraph DX).Adj a b) :
    ∃! c, ∃ f, OrientedFace DX f a b c := by
  obtain ⟨f, ⟨c, hc⟩, huniq⟩ := existsUnique_orientedFace DX hab
  refine ⟨c, ⟨f, hc⟩, ?_⟩
  rintro d ⟨g, hd⟩
  obtain rfl := huniq g ⟨d, hd⟩
  exact (existsUnique_exterior_third DX hab.ne hc.incidence).unique hd.third hc.third

theorem exteriorEdgeFaces_eq_pair {g : Triangle ⊕ Sym2 X} {d : Option X}
    (h : OrientedFace DX f a b c) (hr : OrientedFace DX g b a d) :
    exteriorEdgeFaces DX a b = {f, g} := by
  have hne : f ≠ g := by rintro rfl; exact h.not_reverse hr
  have hi := hr.incidence
  rw [exteriorEdgeFaces_comm] at hi
  symm
  refine eq_of_subset_of_card_le (insert_subset h.incidence (singleton_subset_iff.mpr hi)) ?_
  rw [card_exteriorEdgeFaces DX h.adj, card_pair hne]

theorem orientedFace_or_reverse (hne : a ≠ b) (hi : f ∈ exteriorEdgeFaces DX a b)
    (hc : c ∈ exteriorFaceVertices f ∧ c ≠ a ∧ c ≠ b) :
    OrientedFace DX f a b c ∨ OrientedFace DX f b a c := by
  have hab := (exteriorGraph_adj_iff DX).mpr ⟨hne, f, mem_filter.mp hi⟩
  obtain ⟨_, x, hx⟩ := (existsUnique_orientedFace DX hab).exists
  obtain ⟨_, y, hy⟩ := (existsUnique_orientedFace DX hab.symm).exists
  have hu := existsUnique_exterior_third DX hne hi
  rw [exteriorEdgeFaces_eq_pair DX hx hy, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact .inl (hu.unique hx.third hc ▸ hx)
  exact .inr (hu.unique (y₁ := y) ⟨hy.third.1, hy.third.2.2, hy.third.2.1⟩ hc ▸ hy)

theorem exists_orientedFace (hf : f ∈ exteriorFaces DX) :
    ∃ a b c, OrientedFace DX f a b c := by
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.mp (card_exteriorFaceVertices DX hf)
  have hi : f ∈ exteriorEdgeFaces DX a b := mem_filter.mpr ⟨hf, by simp [he], by simp [he]⟩
  rcases orientedFace_or_reverse DX hab hi (c := c) ⟨by simp [he], hac.symm, hbc.symm⟩ with h | h
  · exact ⟨a, b, c, h⟩
  exact ⟨b, a, c, h⟩

end DelaunayChains.IntegerCoordinates
