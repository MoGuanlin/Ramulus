module

public import DelaunayStretch.LowerBound.FacetCover

@[expose] public noncomputable section

namespace DelaunayStretch.ParabolicLift
open Set

variable {S : Finset Pt} {O O' : Disk} {p a b c d : Pt} {X Y : Set Pt}

theorem diskPlane_le_on_face (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (hp : p ∈ O.face S) : diskPlane O' p ≤ diskPlane O p := by
  obtain ⟨hm, he⟩ := (mem_face_iff_minHeight hO).mp hp
  exact ((mem_facetDisks_iff_isLowerFacet.mp hO').1.le_minHeight hm).trans_eq he

theorem mem_face_iff_diskPlane_eq (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (hp : p ∈ O.face S) : p ∈ O'.face S ↔ diskPlane O' p = diskPlane O p := by
  obtain ⟨hm, he⟩ := (mem_face_iff_minHeight hO).mp hp
  rw [mem_face_iff_minHeight hO', and_iff_right hm, he, eq_comm]

theorem isExposed_face_inter_face (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S) :
    IsExposed ℝ (O.face S) (O.face S ∩ O'.face S) := by
  have hcut : O.face S ∩ O'.face S =
      O.face S ∩ {p | (diskPlane O' - diskPlane O) p = 0} := by
    ext p
    refine and_congr_right fun hp => ?_
    exact (mem_face_iff_diskPlane_eq hO hO' hp).trans sub_eq_zero.symm
  rw [hcut]
  exact Transfer.isExposed_zero_of_nonpos _ fun _ hp =>
    sub_nonpos.mpr (diskPlane_le_on_face hO hO' hp)

theorem convexHull_inter_face (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (hX : X ⊆ O.boundarySites S) :
    convexHull ℝ X ∩ O'.face S = convexHull ℝ (X ∩ O'.boundarySites S) := by
  have hsub := hX.trans (O.boundarySites_subset_face S)
  have he := isExposed_face_inter_face hO hO'
  have hcut := Transfer.convexHull_inter_of_isExtreme (O.convex_face S)
    (he.convex (O.convex_face S)) he.isExtreme hsub
  rw [← inter_assoc, inter_eq_self_of_subset_left (convexHull_min hsub (O.convex_face S)),
    ← inter_assoc, inter_eq_self_of_subset_left hsub] at hcut
  rw [← sites_inter_face hO', ← inter_assoc,
    inter_eq_self_of_subset_left (hX.trans inter_subset_left)]
  exact hcut

theorem face_inter_face (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S) :
    O.face S ∩ O'.face S = convexHull ℝ (O.boundarySites S ∩ O'.boundarySites S) :=
  convexHull_inter_face hO hO' Subset.rfl

theorem face_inter_face_nonempty_iff (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S) :
    (O.face S ∩ O'.face S).Nonempty ↔ (O.boundarySites S ∩ O'.boundarySites S).Nonempty := by
  rw [face_inter_face hO hO', convexHull_nonempty_iff]

theorem face_subset_face_iff (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S) :
    O.face S ⊆ O'.face S ↔ O = O' := by
  have hf := mem_facetDisks_iff_isLowerFacet.mp hO
  refine ⟨fun h => hf.exists_unique_diskPlane.unique rfl (hf.eq_of_contacts_subset ?_),
    fun h => h ▸ Subset.rfl⟩
  rw [contacts_diskPlane, contacts_diskPlane, ← sites_inter_face hO, ← sites_inter_face hO']
  exact inter_subset_inter_right _ h

theorem face_inter_face_of_two (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (hne : O ≠ O') (hab : a ≠ b) (ha : a ∈ O.boundarySites S ∩ O'.boundarySites S)
    (hb : b ∈ O.boundarySites S ∩ O'.boundarySites S) :
    O.face S ∩ O'.face S = segment ℝ a b := by
  have hc := Disk.circle_inter_circle_of_two hne hab ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩
  rw [face_inter_face hO hO', ← convexHull_pair]
  congr 1
  refine Subset.antisymm ?_ (insert_subset ha (singleton_subset_iff.mpr hb))
  rw [← hc]
  exact fun _ hp => ⟨hp.1.2, hp.2.2⟩

theorem face_inter_face_cases (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (hne : O ≠ O') :
    Disjoint (O.face S) (O'.face S) ∨
    (∃ a ∈ O.boundarySites S ∩ O'.boundarySites S, O.face S ∩ O'.face S = {a}) ∨
    ∃ a b, O.IsFaceEdge S a b ∧ O'.IsFaceEdge S a b ∧
      O.face S ∩ O'.face S = segment ℝ a b := by
  rcases (O.boundarySites S ∩ O'.boundarySites S).subsingleton_or_nontrivial with hs | hs
  · rcases hs.eq_empty_or_singleton with h | ⟨a, h⟩
    · left
      rw [disjoint_iff_inter_eq_empty, face_inter_face hO hO', h, convexHull_empty]
    · refine Or.inr (Or.inl ⟨a, h.symm ▸ mem_singleton a, ?_⟩)
      rw [face_inter_face hO hO', h, convexHull_singleton]
  · obtain ⟨a, ha, b, hb, hab⟩ := hs
    have hseg := face_inter_face_of_two hO hO' hne hab ha hb
    refine Or.inr (Or.inr ⟨a, b, ⟨hab, ?_⟩, ⟨hab, ?_⟩, hseg⟩)
    · rw [← hseg]
      exact isExposed_face_inter_face hO hO'
    · rw [← hseg, inter_comm]
      exact isExposed_face_inter_face hO' hO

theorem common_faceEdge_of_notMem_site (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (hne : O ≠ O') (hp : p ∈ O.face S ∩ O'.face S) (hs : p ∉ S) :
    ∃ a b, O.IsFaceEdge S a b ∧ O'.IsFaceEdge S a b ∧
      O.face S ∩ O'.face S = segment ℝ a b ∧ p ∈ openSegment ℝ a b := by
  rcases face_inter_face_cases hO hO' hne with hd | ⟨a, ha, h⟩ | ⟨a, b, he, he', h⟩
  · exact (disjoint_left.mp hd hp.1 hp.2).elim
  · rw [h, mem_singleton_iff] at hp
    exact (hs (hp ▸ ha.1.1)).elim
  · exact ⟨a, b, he, he', h, mem_openSegment_of_ne_left_right
      (fun e => hs (e ▸ he.left_mem.1)) (fun e => hs (e ▸ he.right_mem.1)) (h ▸ hp)⟩

theorem disjoint_openSegment_sites_of_faceEdge (hO : O ∈ facetDisks S)
    (he : O.IsFaceEdge S a b) : Disjoint (openSegment ℝ a b) (S : Set Pt) :=
  (mem_facetDisks.mp hO).1.mono_left he.openSegment_subset_openDisk

theorem endpoints_mem_of_mem_openSegment (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (he : O.IsFaceEdge S a b) (hX : X ⊆ O'.boundarySites S)
    (hp : p ∈ openSegment ℝ a b) (hx : p ∈ convexHull ℝ X) : a ∈ X ∧ b ∈ X := by
  have h : p ∈ convexHull ℝ (X ∩ O.boundarySites S) := by
    rw [← convexHull_inter_face hO' hO hX]
    exact ⟨hx, he.exposed.subset (openSegment_subset_segment ℝ a b hp)⟩
  obtain ⟨ha, hb⟩ := he.endpoints_mem_of_mem_openSegment inter_subset_right h hp
  exact ⟨ha.1, hb.1⟩

theorem faceEdge_of_mem_openSegment (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (he : O.IsFaceEdge S a b) (hp : p ∈ openSegment ℝ a b) (hp' : p ∈ O'.face S) :
    O'.IsFaceEdge S a b := by
  by_cases hne : O' = O
  · rwa [hne]
  obtain ⟨ha, hb⟩ := endpoints_mem_of_mem_openSegment hO hO' he Subset.rfl hp hp'
  refine ⟨he.ne, ?_⟩
  rw [← face_inter_face_of_two hO' hO hne he.ne ⟨ha, he.left_mem⟩ ⟨hb, he.right_mem⟩]
  exact isExposed_face_inter_face hO' hO

theorem mem_convexHull_iff_of_mem_site (hO : O ∈ facetDisks S)
    (hX : X ⊆ O.boundarySites S) (hs : p ∈ S) : p ∈ convexHull ℝ X ↔ p ∈ X := by
  refine ⟨fun hp => ?_, fun hp => subset_convexHull ℝ X hp⟩
  have hsub : convexHull ℝ X ⊆ O.face S := convexHull_mono hX
  have he : p ∈ (O.face S).extremePoints ℝ := by
    rw [O.extremePoints_face, ← sites_inter_face hO]
    exact ⟨hs, hsub hp⟩
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hp, he⟩)

theorem convexHull_inter_convexHull_of_ne (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (hne : O ≠ O') (hX : X ⊆ O.boundarySites S) (hY : Y ⊆ O'.boundarySites S) :
    convexHull ℝ X ∩ convexHull ℝ Y = convexHull ℝ (X ∩ Y) := by
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro p ⟨hx, hy⟩
  by_cases hs : p ∈ S
  · exact subset_convexHull ℝ _ ⟨(mem_convexHull_iff_of_mem_site hO hX hs).mp hx,
      (mem_convexHull_iff_of_mem_site hO' hY hs).mp hy⟩
  have hp : p ∈ O.face S ∩ O'.face S := ⟨convexHull_mono hX hx, convexHull_mono hY hy⟩
  obtain ⟨a, b, he, he', _, hab⟩ := common_faceEdge_of_notMem_site hO hO' hne hp hs
  obtain ⟨hax, hbx⟩ := he.endpoints_mem_of_mem_openSegment hX hx hab
  obtain ⟨hay, hby⟩ := he'.endpoints_mem_of_mem_openSegment hY hy hab
  exact (convex_convexHull ℝ (X ∩ Y)).openSegment_subset
    (subset_convexHull ℝ _ ⟨hax, hay⟩) (subset_convexHull ℝ _ ⟨hbx, hby⟩) hab

theorem region_inter_region_of_ne {T U : Triangle}
    (hT : T.circumdisk ∈ facetDisks S) (hU : U.circumdisk ∈ facetDisks S)
    (hne : T.circumdisk ≠ U.circumdisk) (ht : T.vertices ⊆ S) (hu : U.vertices ⊆ S) :
    T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt)) :=
  convexHull_inter_convexHull_of_ne hT hU hne (fun _ hp => ⟨ht hp, T.on_circle hp⟩)
    (fun _ hp => ⟨hu hp, U.on_circle hp⟩)

private theorem subset_of_isExtreme_of_mem_interior {A B : Set Pt}
    (he : IsExtreme ℝ A B) (hp : p ∈ interior A) (hb : p ∈ B) : A ⊆ B := by
  intro q hq
  have h := AffineMap.lineMap_apply_one (k := ℝ) q p
  obtain ⟨t, ht1, ht⟩ := AffineMap.lineMap_continuous.tendsto' _ _ h |>.eventually_mem
    (mem_interior_iff_mem_nhds.mp hp) |>.exists_gt
  apply he.left_mem_of_mem_openSegment hq ht hb
  nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) q p, ← image_openSegment]
  exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, ht1⟩, h⟩

theorem disjoint_interior_face_of_ne (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (hne : O ≠ O') : Disjoint (interior (O.face S)) (O'.face S) := by
  refine disjoint_left.mpr fun p hp hp' => hne ((face_subset_face_iff hO hO').mp ?_)
  have he := (isExposed_face_inter_face hO hO').isExtreme
  exact (subset_of_isExtreme_of_mem_interior he hp ⟨interior_subset hp, hp'⟩).trans
    inter_subset_right

theorem disjoint_interior_face_faceEdge (hO : O ∈ facetDisks S) (hO' : O' ∈ facetDisks S)
    (he : O'.IsFaceEdge S a b) : Disjoint (interior (O.face S)) (segment ℝ a b) := by
  by_cases hne : O = O'
  · subst O'
    refine disjoint_left.mpr fun p hp hs => ?_
    have heq := Subset.antisymm (subset_of_isExtreme_of_mem_interior he.exposed.isExtreme hp hs)
      he.exposed.subset
    have hc := (mem_facetDisks.mp hO).2
    rw [← O.extremePoints_face, heq, Transfer.extremePoints_segment, ncard_pair he.ne] at hc
    exact (by decide : ¬ 3 ≤ 2) hc
  · exact (disjoint_interior_face_of_ne hO hO' hne).mono_right he.exposed.subset

end DelaunayStretch.ParabolicLift
