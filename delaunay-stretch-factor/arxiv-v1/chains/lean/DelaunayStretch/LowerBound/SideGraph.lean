module

public import DelaunayStretch.LowerBound.FacetIntersections

@[expose] public noncomputable section

namespace DelaunayStretch.ParabolicLift
open Set Side

def sideGraph (S : Finset Pt) : SimpleGraph S where
  Adj a b := ∃ O ∈ facetDisks S, O.IsFaceEdge S a.val b.val
  symm := ⟨by
    rintro a b ⟨O, hO, he⟩
    exact ⟨O, hO, he.symm⟩⟩
  loopless := ⟨by
    rintro a ⟨_, _, he⟩
    exact he.ne rfl⟩

variable {S : Finset Pt} {O : Disk} {a b : S}

theorem sideGraph_adj :
    (sideGraph S).Adj a b ↔ ∃ O ∈ facetDisks S, O.IsFaceEdge S a.val b.val :=
  Iff.rfl

theorem sideGraph_adj_of_faceEdge (hO : O ∈ facetDisks S) (he : O.IsFaceEdge S a.val b.val) :
    (sideGraph S).Adj a b :=
  ⟨O, hO, he⟩

theorem faceEdge_of_sideGraph_adj (hO : O ∈ facetDisks S) (hab : (sideGraph S).Adj a b)
    {p : Pt} (hp : p ∈ openSegment ℝ a.val b.val) (hf : p ∈ O.face S) :
    O.IsFaceEdge S a.val b.val := by
  obtain ⟨_, hB, he⟩ := sideGraph_adj.mp hab
  exact faceEdge_of_mem_openSegment hB hO he hp hf

theorem disjoint_interior_face_of_sideGraph_adj (hO : O ∈ facetDisks S)
    (hab : (sideGraph S).Adj a b) :
    Disjoint (interior (O.face S)) (segment ℝ a.val b.val) := by
  obtain ⟨_, hB, he⟩ := sideGraph_adj.mp hab
  exact disjoint_interior_face_faceEdge hO hB he

theorem exists_sideGraph_arc_walk (s : Side) (hO : O ∈ facetDisks S)
    (ha : a.val ∈ O.circle) (hb : b.val ∈ O.circle)
    (hab : O.arcPos s a.val ≤ O.arcPos s b.val) :
    ∃ w : (sideGraph S).Walk a b,
      (∀ e ∈ w.darts, O.IsFaceEdge S e.fst.val e.snd.val ∧
        O.arcPos s e.fst.val < O.arcPos s e.snd.val) ∧
      walkCost dist w ≤ O.radius * (O.arcPos s b.val - O.arcPos s a.val) := by
  induction ht : O.arcTail s a b using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    subst T
    rcases hab.eq_or_lt with he | hlt
    · have h : a = b := Subtype.ext (O.arcPos_injOn s ha hb he)
      subst b
      exact ⟨.nil, by simp, by simp⟩
    obtain ⟨c, hc, hedge, _⟩ := O.exists_next_arcSite s ha hb hlt
    obtain ⟨hcO, hac, hcb⟩ := (O.mem_arcTail s).mp hc
    obtain ⟨w, hw, hcost⟩ := ih _ (O.arcTail_ssubset s hc) hcO hcb rfl
    refine ⟨.cons (sideGraph_adj_of_faceEdge hO hedge) w, ?_, ?_⟩
    · intro e he
      rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨hedge, hac⟩
      · exact hw e he
    · rw [walkCost_cons]
      refine (add_le_add (O.chord_le_arc s _ _ ha hcO hac.le) hcost).trans_eq ?_
      rw [← mul_add, add_comm, sub_add_sub_cancel]

theorem sideGraph_reachable_of_facet (hO : O ∈ facetDisks S)
    (ha : a.val ∈ O.circle) (hb : b.val ∈ O.circle) :
    (sideGraph S).Reachable a b := by
  rcases le_total (O.arcPos upper a.val) (O.arcPos upper b.val) with h | h
  · obtain ⟨w, _⟩ := exists_sideGraph_arc_walk upper hO ha hb h
    exact w.reachable
  · obtain ⟨w, _⟩ := exists_sideGraph_arc_walk upper hO hb ha h
    exact w.reachable.symm

theorem sideGraph_reachable (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤) (u v : S) :
    (sideGraph S).Reachable u v := by
  let P (O : Disk) := ∃ a : S, a.val ∈ O.circle ∧ (sideGraph S).Reachable u a
  let N (O : Disk) := ¬P O
  let unionOf (Q : Disk → Prop) := ⋃ O ∈ facetDisks S, ⋃ (_ : Q O), O.face S
  have closed (Q : Disk → Prop) : IsClosed (unionOf Q) :=
    isClosed_biUnion_finset fun O _ => isClosed_iUnion_of_finite fun _ => O.isClosed_face S
  have mem (Q : Disk → Prop) (p : Pt) :
      p ∈ unionOf Q ↔ ∃ O ∈ facetDisks S, Q O ∧ p ∈ O.face S := by
    simp only [unionOf, mem_iUnion, exists_prop]
  have covers : convexHull ℝ (S : Set Pt) ⊆ unionOf P ∪ unionOf N := by
    intro p hp
    obtain ⟨O, hO, hf⟩ := face_cover hspan hp
    by_cases h : P O
    · exact Or.inl ((mem P p).mpr ⟨O, hO, h, hf⟩)
    · exact Or.inr ((mem N p).mpr ⟨O, hO, h, hf⟩)
  obtain ⟨A, hA, hu⟩ := exists_facetDisk_of_mem_site hspan u.property
  obtain ⟨B, hB, hv⟩ := exists_facetDisk_of_mem_site hspan v.property
  by_contra h
  have hN : N B := by
    rintro ⟨a, ha, hua⟩
    exact h (hua.trans (sideGraph_reachable_of_facet hB ha hv.2))
  obtain ⟨p, _, hp, hn⟩ := isPreconnected_closed_iff.mp
    (convex_convexHull ℝ (S : Set Pt)).isPreconnected _ _ (closed P) (closed N) covers
    ⟨u, subset_convexHull ℝ _ u.property,
      (mem P u).mpr ⟨A, hA, ⟨u, hu.2, .rfl⟩, A.boundarySites_subset_face S hu⟩⟩
    ⟨v, subset_convexHull ℝ _ v.property,
      (mem N v).mpr ⟨B, hB, hN, B.boundarySites_subset_face S hv⟩⟩
  obtain ⟨O, hO, ⟨a, ha, hua⟩, hf⟩ := (mem P p).mp hp
  obtain ⟨O', hO', hnot, hf'⟩ := (mem N p).mp hn
  obtain ⟨b, hb, hb'⟩ := (face_inter_face_nonempty_iff hO hO').mp ⟨p, hf, hf'⟩
  exact hnot ⟨⟨b, hb.1⟩, hb'.2, hua.trans (sideGraph_reachable_of_facet hO ha hb.2)⟩

theorem sideGraph_connected (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤) :
    (sideGraph S).Connected := by
  obtain ⟨p, hp⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ Pt Pt
    (affineSpan_eq_top_of_lift hspan)
  have : Nonempty S := ⟨⟨p, hp⟩⟩
  exact ⟨sideGraph_reachable hspan⟩

end DelaunayStretch.ParabolicLift

namespace DelaunayStretch.LowerBound.TwoWingChain
open Ladder Side ParabolicLift

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}
  {i : Fin (wingCount R n + wingCount R n + 1)} {s : Side}

def tagSite (n : ℕ) (hm : 0 < m) (t : Tag (wingCount R n + wingCount R n)) :
    hexSites C n m := by
  refine ⟨(twoWingChain C n).pos t, ?_⟩
  cases t with
  | source => exact leftTerminal_mem_hexSites C n hm
  | sink => exact rightTerminal_mem_hexSites C n hm
  | gate j s =>
    rw [← tag_gate]
    exact railSamples_subset_hexSites C n m (pos_tag_mem_railSamples C hm _ s)

@[simp] theorem tagSite_val (hm : 0 < m) (t : Tag (wingCount R n + wingCount R n)) :
    (tagSite C n hm t).val = (twoWingChain C n).pos t := rfl

end DelaunayStretch.LowerBound.TwoWingChain
