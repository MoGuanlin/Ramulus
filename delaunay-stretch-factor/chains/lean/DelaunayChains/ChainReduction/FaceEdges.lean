module

public import DelaunayChains.ChainReduction.Faces

@[expose] public noncomputable section

namespace DelaunayChains

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S) {O : Disk} {p : Pt}

theorem exists_mem_face_unique (hO : O ∈ D.circumdisks) :
    ∃ q ∈ O.face S, ∀ O' ∈ D.circumdisks, q ∈ O'.face S → O' = O := by
  classical
  obtain ⟨T, hT, hTO⟩ := D.mem_circumdisks.mp hO
  obtain ⟨a, b, c, _, _, _, hv⟩ := Finset.card_eq_three.mp T.card_vertices
  have h : (T.vertices : Set Pt) ⊆ O.face S :=
    fun _ hx => (D.region_subset_face_iff hT hO).mpr hTO (T.vertex_mem_region hx)
  simp only [hv, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff] at h
  obtain ⟨ha, hb, hc⟩ := h
  have hbc := (O.convex_face S).midpoint_mem hb hc
  have hq := (O.convex_face S).midpoint_mem ha hbc
  refine ⟨_, hq, fun O' hO' hq' => ?_⟩
  have he := (D.isExposed_face_inter_face hO hO').isExtreme
  have hcut : midpoint ℝ a (midpoint ℝ b c) ∈ O.face S ∩ O'.face S := ⟨hq, hq'⟩
  have hm := he.right_mem_of_mem_openSegment ha hbc hcut (midpoint_mem_openSegment ..)
  have hsub : (T.vertices : Set Pt) ⊆ O'.face S := by
    simp only [hv, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨(he.left_mem_of_mem_openSegment ha hbc hcut (midpoint_mem_openSegment ..)).2,
      (he.left_mem_of_mem_openSegment hb hc hm (midpoint_mem_openSegment ..)).2,
      (he.right_mem_of_mem_openSegment hb hc hm (midpoint_mem_openSegment ..)).2⟩
  exact ((D.region_subset_face_iff hT hO').mp
    (convexHull_min hsub (O'.convex_face S))).symm.trans hTO

theorem closure_unique_face (hO : O ∈ D.circumdisks) :
    closure {q ∈ O.face S | ∀ O' ∈ D.circumdisks, q ∈ O'.face S → O' = O} = O.face S := by
  refine Set.Subset.antisymm (closure_minimal (fun _ h => h.1) (O.isClosed_face S)) ?_
  obtain ⟨q, hq, hu⟩ := D.exists_mem_face_unique hO
  intro p hp
  refine closure_mono ?_ (segment_subset_closure_openSegment (right_mem_segment ℝ q p))
  intro z hz
  have hf := (O.convex_face S).openSegment_subset hq hp hz
  refine ⟨hf, fun O' hO' hz' => hu O' hO' ?_⟩
  exact ((D.isExposed_face_inter_face hO hO').isExtreme.left_mem_of_mem_openSegment
    hq hp ⟨hf, hz'⟩ hz).2

theorem iUnion_regions_eq_face (hO : O ∈ D.circumdisks) :
    (⋃ T ∈ D.triangles, ⋃ (_ : T.circumdisk = O), T.region) = O.face S := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset_iff.mpr fun T hT =>
    Set.iUnion_subset fun h => (D.region_subset_face_iff hT hO).mpr h) ?_
  rw [← D.closure_unique_face hO]
  refine closure_minimal ?_ (isClosed_biUnion_finset fun T _ =>
    isClosed_iUnion_of_finite fun _ => T.isClosed_region)
  rintro q ⟨hq, hu⟩
  obtain ⟨T, hT, ht⟩ := D.cover q (O.face_subset_hull S hq)
  have hTO := hu _ (D.circumdisk_mem hT) (D.region_subset_face hT ht)
  exact Set.mem_iUnion₂.mpr ⟨T, hT, Set.mem_iUnion.mpr ⟨hTO, ht⟩⟩

theorem face_triangle_cover (hO : O ∈ D.circumdisks) (hp : p ∈ O.face S) :
    ∃ T ∈ D.triangles, T.circumdisk = O ∧ p ∈ T.region := by
  rw [← D.iUnion_regions_eq_face hO] at hp
  simpa only [Set.mem_iUnion, exists_prop] using hp

end DelaunayTriangulation

namespace ChainReduction

theorem extremePoints_segment (a b : Pt) :
    (segment ℝ a b).extremePoints ℝ = {a, b} := by
  have left (x y : Pt) : x ∈ (segment ℝ x y).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset (segment_subset_closedBall_right x y)
      ⟨left_mem_segment ℝ x y, StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _
        (Metric.mem_sphere.mpr rfl)⟩
  refine Set.Subset.antisymm ?_ (Set.insert_subset (left a b) (Set.singleton_subset_iff.mpr ?_))
  · rw [← convexHull_pair]
    exact extremePoints_convexHull_subset
  · rw [segment_symm]
    exact left b a

end ChainReduction

namespace Disk

structure IsFaceEdge (O : Disk) (S : Finset Pt) (a b : Pt) : Prop where
  ne : a ≠ b
  exposed : IsExposed ℝ (O.face S) (segment ℝ a b)

namespace IsFaceEdge

variable {S : Finset Pt} {O : Disk} {a b : Pt} (he : O.IsFaceEdge S a b)

include he

theorem symm : O.IsFaceEdge S b a :=
  ⟨he.ne.symm, by rw [segment_symm]; exact he.exposed⟩

theorem inter_boundarySites : segment ℝ a b ∩ O.boundarySites S = {a, b} := by
  rw [← O.extremePoints_face, ← he.exposed.isExtreme.extremePoints_eq,
    ChainReduction.extremePoints_segment]

theorem left_mem : a ∈ O.boundarySites S := by
  have ha : a ∈ segment ℝ a b ∩ O.boundarySites S := by rw [he.inter_boundarySites]; simp
  exact ha.2

theorem right_mem : b ∈ O.boundarySites S := he.symm.left_mem

theorem openSegment_subset_openDisk : openSegment ℝ a b ⊆ O.openDisk :=
  openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall he.left_mem.2)
    (Metric.sphere_subset_closedBall he.right_mem.2) he.ne

theorem endpoints_mem_of_mem_openSegment {X : Set Pt} {p : Pt}
    (hX : X ⊆ O.boundarySites S) (hp : p ∈ convexHull ℝ X) (hz : p ∈ openSegment ℝ a b) :
    a ∈ X ∧ b ∈ X := by
  have left {x y : Pt} (hxy : O.IsFaceEdge S x y) (h : p ∈ openSegment ℝ x y) : x ∈ X := by
    have hcut := ChainReduction.convexHull_inter_of_isExtreme (O.convex_face S)
      (convex_segment x y) hxy.exposed.isExtreme (hX.trans (O.boundarySites_subset_face S))
    have hp' : p ∈ convexHull ℝ (X ∩ segment ℝ x y) := by
      rw [← hcut]
      exact ⟨hp, openSegment_subset_segment ℝ x y h⟩
    by_contra hx
    have hs : X ∩ segment ℝ x y ⊆ {y} := by
      rintro q ⟨hq, hq'⟩
      have hpair : q ∈ ({x, y} : Set Pt) := by
        rw [← hxy.inter_boundarySites]
        exact ⟨hq', hX hq⟩
      exact hpair.resolve_left fun hqx => hx (hqx ▸ hq)
    have hpy : p = y := convexHull_min hs (convex_singleton y) hp'
    exact hxy.ne (right_mem_openSegment_iff.mp (hpy ▸ h))
  exact ⟨left he hz, left he.symm (by rwa [openSegment_symm])⟩

end IsFaceEdge

theorem circle_inter_circle_of_two {O O' : Disk} (hne : O ≠ O') {a b : Pt} (hab : a ≠ b)
    (ha : a ∈ O.circle ∩ O'.circle) (hb : b ∈ O.circle ∩ O'.circle) :
    O.circle ∩ O'.circle = {a, b} :=
  Set.Subset.antisymm (fun _ hp => eq_or_eq_of_mem_circles hne hab ha hb hp)
    (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))

end Disk

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S) {O O' : Disk} {a b p : Pt}

theorem disjoint_openSegment_sites_of_faceEdge (hO : O ∈ D.circumdisks)
    (he : O.IsFaceEdge S a b) : Disjoint (openSegment ℝ a b) (S : Set Pt) :=
  Set.disjoint_left.mpr fun p hp hs => (D.power_nonneg_of_mem_circumdisks hO hs).not_gt
    ((O.power_neg_iff p).mpr (he.openSegment_subset_openDisk hp))

theorem triangle_of_faceEdge (hO : O ∈ D.circumdisks) (he : O.IsFaceEdge S a b) :
    ∃ T ∈ D.triangles, T.circumdisk = O ∧ a ∈ T.vertices ∧ b ∈ T.vertices := by
  obtain ⟨T, hT, hTO, hp⟩ := D.face_triangle_cover hO
    (he.exposed.subset (midpoint_mem_segment a b))
  have hv : (T.vertices : Set Pt) ⊆ O.boundarySites S := by
    rw [← hTO]
    exact D.vertices_subset_boundarySites hT
  exact ⟨T, hT, hTO, he.endpoints_mem_of_mem_openSegment hv hp (midpoint_mem_openSegment ..)⟩

theorem adj_of_faceEdge (hO : O ∈ D.circumdisks) (he : O.IsFaceEdge S a b) :
    D.graph.Adj ⟨a, he.left_mem.1⟩ ⟨b, he.right_mem.1⟩ := by
  obtain ⟨T, hT, _, ha, hb⟩ := D.triangle_of_faceEdge hO he
  exact ⟨fun h => he.ne (congrArg Subtype.val h), T, hT, ha, hb⟩

theorem face_inter_face_of_two (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks)
    (hne : O ≠ O') (hab : a ≠ b) (ha : a ∈ O.boundarySites S ∩ O'.boundarySites S)
    (hb : b ∈ O.boundarySites S ∩ O'.boundarySites S) :
    O.face S ∩ O'.face S = segment ℝ a b := by
  have hc := Disk.circle_inter_circle_of_two hne hab ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩
  have hsites : O.boundarySites S ∩ O'.boundarySites S = {a, b} := by
    refine Set.Subset.antisymm ?_ (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
    rw [← hc]
    exact fun _ hp => ⟨hp.1.2, hp.2.2⟩
  rw [D.face_inter_face hO hO', hsites, convexHull_pair]

theorem face_inter_face_cases (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks)
    (hne : O ≠ O') :
    Disjoint (O.face S) (O'.face S) ∨
    (∃ a ∈ O.boundarySites S ∩ O'.boundarySites S, O.face S ∩ O'.face S = {a}) ∨
    ∃ a b, O.IsFaceEdge S a b ∧ O'.IsFaceEdge S a b ∧
      O.face S ∩ O'.face S = segment ℝ a b := by
  rcases (O.boundarySites S ∩ O'.boundarySites S).subsingleton_or_nontrivial with hs | hs
  · rcases hs.eq_empty_or_singleton with h | ⟨a, h⟩
    · left
      rw [Set.disjoint_iff_inter_eq_empty, D.face_inter_face hO hO', h, convexHull_empty]
    · refine Or.inr (Or.inl ⟨a, by rw [h]; exact Set.mem_singleton a, ?_⟩)
      rw [D.face_inter_face hO hO', h, convexHull_singleton]
  · obtain ⟨a, ha, b, hb, hab⟩ := hs
    have hseg := D.face_inter_face_of_two hO hO' hne hab ha hb
    have he := D.isExposed_face_inter_face hO hO'
    have he' := D.isExposed_face_inter_face hO' hO
    rw [hseg] at he
    rw [Set.inter_comm, hseg] at he'
    exact Or.inr (Or.inr ⟨a, b, ⟨hab, he⟩, ⟨hab, he'⟩, hseg⟩)

theorem common_faceEdge_of_notMem_site (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks)
    (hne : O ≠ O') (hp : p ∈ O.face S ∩ O'.face S) (hs : p ∉ S) :
    ∃ a b, O.IsFaceEdge S a b ∧ O'.IsFaceEdge S a b ∧
      O.face S ∩ O'.face S = segment ℝ a b ∧ p ∈ openSegment ℝ a b := by
  rcases D.face_inter_face_cases hO hO' hne with hd | ⟨a, ha, h⟩ | ⟨a, b, he, he', h⟩
  · exact (Set.disjoint_left.mp hd hp.1 hp.2).elim
  · rw [h, Set.mem_singleton_iff] at hp
    exact (hs (hp ▸ ha.1.1)).elim
  · refine ⟨a, b, he, he', h, mem_openSegment_of_ne_left_right ?_ ?_ (h ▸ hp)⟩
    · exact fun hap => hs (hap ▸ he.left_mem.1)
    · exact fun hbp => hs (hbp ▸ he.right_mem.1)

end DelaunayTriangulation
end DelaunayChains
