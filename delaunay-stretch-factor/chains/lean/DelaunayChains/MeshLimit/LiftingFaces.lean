module

public import DelaunayChains.MeshLimit.LiftingCoverage
public import DelaunayChains.MeshLimit.PrescribedEdges

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set

variable {S : Finset Pt} {O O' : Disk} {a b p : Pt} {X Y : Set Pt}

theorem retained_empty (hO : O ∈ retainedDisks S) : Disjoint (S : Set Pt) O.openDisk :=
  (mem_retainedDisks.mp hO).1

theorem liftPlane_le_on_face (he : Disjoint (S : Set Pt) O'.openDisk)
    (hp : p ∈ O.face S) : liftPlane O' p ≤ liftPlane O p := by
  rw [← sub_le_sub_iff_left (J₂ p), sub_liftPlane_eq_power, sub_liftPlane_eq_power]
  exact power_le_on_face he hp

theorem isExposed_liftPlane_eq (O : Disk) (he : Disjoint (S : Set Pt) O'.openDisk) :
    IsExposed ℝ (O.face S) (O.face S ∩ {p | liftPlane O' p = liftPlane O p}) := by
  simpa only [FunLike.coe_sub, Pi.sub_apply, sub_eq_zero] using
    ChainReduction.isExposed_zero_of_nonpos (A := O.face S) (liftPlane O' - liftPlane O)
      (fun _ hp => sub_nonpos.mpr (liftPlane_le_on_face he hp))

theorem face_inter_liftPlane_eq (O : Disk) (he : Disjoint (S : Set Pt) O'.openDisk) :
    O.face S ∩ {p | liftPlane O' p = liftPlane O p} =
      convexHull ℝ (O.boundarySites S ∩ O'.boundarySites S) := by
  have h := isExposed_liftPlane_eq O he
  have hcut := ChainReduction.convexHull_inter_of_isExtreme (O.convex_face S)
    (h.convex (O.convex_face S)) h.isExtreme (O.boundarySites_subset_face S)
  refine (inter_eq_self_of_subset_right h.subset).symm.trans (hcut.trans ?_)
  congr 1
  ext p
  refine and_congr_right fun hp => ?_
  have heq := liftPlane_eq_iff.mpr hp.2
  exact ⟨fun hq => ⟨hp.1, liftPlane_eq_iff.mp (hq.2.trans heq)⟩,
    fun hq => ⟨O.boundarySites_subset_face S hp, (liftPlane_eq_iff.mpr hq.2).trans heq.symm⟩⟩

theorem empty_face_inter_face (he : Disjoint (S : Set Pt) O.openDisk)
    (he' : Disjoint (S : Set Pt) O'.openDisk) :
    O.face S ∩ O'.face S = convexHull ℝ (O.boundarySites S ∩ O'.boundarySites S) := by
  refine Set.Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rw [← face_inter_liftPlane_eq O he']
  exact fun _ hp => ⟨hp.1, (liftPlane_le_on_face he' hp.1).antisymm
    (liftPlane_le_on_face he hp.2)⟩

theorem isExposed_face_inter_face (he : Disjoint (S : Set Pt) O.openDisk)
    (he' : Disjoint (S : Set Pt) O'.openDisk) :
    IsExposed ℝ (O.face S) (O.face S ∩ O'.face S) := by
  rw [empty_face_inter_face he he', ← face_inter_liftPlane_eq O he']
  exact isExposed_liftPlane_eq O he'

theorem isFaceEdge_of_common_pair (he : Disjoint (S : Set Pt) O'.openDisk) (hab : a ≠ b)
    (hpair : O.boundarySites S ∩ O'.boundarySites S = {a, b}) :
    O.IsFaceEdge S a b := by
  have h := isExposed_liftPlane_eq O he
  rw [face_inter_liftPlane_eq O he, hpair, convexHull_pair] at h
  exact ⟨hab, h⟩

theorem liftPlane_eq_set_of_common_pair (hO : O ∈ retainedDisks S) (hab : a ≠ b)
    (hpair : O.boundarySites S ∩ O'.boundarySites S = {a, b}) :
    {p | liftPlane O' p = liftPlane O p} = (line[ℝ, a, b] : Set Pt) := by
  have hagree : EqOn (liftPlane O') (liftPlane O) {a, b} := by
    rw [← hpair]
    exact fun _ hp => (liftPlane_eq_iff.mpr hp.2.2).trans (liftPlane_eq_iff.mpr hp.1.2).symm
  have hc : Collinear ℝ {p | liftPlane O' p = liftPlane O p} := by
    by_contra hn
    have e : liftPlane O' = liftPlane O :=
      AffineMap.ext_on ((affineSpan_eq_top_iff_not_collinear _).mpr hn) (fun _ hp => hp)
    have hs : O'.boundarySites S = O.boundarySites S := by
      rw [← equalitySites_liftPlane, ← equalitySites_liftPlane S O, e]
    rw [hs, inter_self] at hpair
    exact retained_noncollinear hO (hpair.symm ▸ collinear_pair ℝ a b)
  refine Set.Subset.antisymm (fun _ hp => ?_) (fun _ hp => AffineMap.eqOn_affineSpan hagree hp)
  exact hc.mem_affineSpan_of_mem_of_ne (hagree (mem_insert ..))
    (hagree (mem_insert_of_mem _ (mem_singleton _))) hp hab

theorem retained_face_inter_cases (hO : O ∈ retainedDisks S) (hO' : O' ∈ retainedDisks S)
    (hne : O ≠ O') :
    Disjoint (O.face S) (O'.face S) ∨
    (∃ a ∈ O.boundarySites S ∩ O'.boundarySites S, O.face S ∩ O'.face S = {a}) ∨
    ∃ a b, O.IsFaceEdge S a b ∧ O'.IsFaceEdge S a b ∧
      O.face S ∩ O'.face S = segment ℝ a b := by
  have he := retained_empty hO
  have he' := retained_empty hO'
  rw [Set.disjoint_iff_inter_eq_empty, empty_face_inter_face he he']
  rcases (O.boundarySites S ∩ O'.boundarySites S).subsingleton_or_nontrivial with hs | hs
  · rcases hs.eq_empty_or_singleton with h | ⟨a, h⟩
    · exact .inl (by rw [h, convexHull_empty])
    · exact .inr (.inl ⟨a, h.symm ▸ mem_singleton a, by rw [h, convexHull_singleton]⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := hs
  have hpair : O.boundarySites S ∩ O'.boundarySites S = {a, b} := by
    refine Set.Subset.antisymm (fun _ hp => ?_) (pair_subset ha hb)
    exact Disk.eq_or_eq_of_mem_circles hne hab ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩
      ⟨hp.1.2, hp.2.2⟩
  exact .inr (.inr ⟨a, b, isFaceEdge_of_common_pair he' hab hpair,
    isFaceEdge_of_common_pair he hab ((inter_comm ..).trans hpair),
    by rw [hpair, convexHull_pair]⟩)

theorem site_extreme_of_mem_face (he : Disjoint (S : Set Pt) O.openDisk)
    (hs : p ∈ S) (hp : p ∈ O.face S) : p ∈ (O.face S).extremePoints ℝ := by
  have hle : J₂ p ≤ liftPlane O p := by
    rw [← sub_nonpos, sub_liftPlane_eq_power, Disk.power_nonpos_iff]
    exact O.face_subset_closedDisk S hp
  rw [O.extremePoints_face]
  exact ⟨hs, liftPlane_eq_iff.mp ((liftPlane_le_on_iff.mpr he p hs).antisymm hle)⟩

theorem sites_inter_hull_contacts (he : Disjoint (S : Set Pt) O.openDisk)
    (hX : X ⊆ O.boundarySites S) : (S : Set Pt) ∩ convexHull ℝ X = X := by
  refine Set.Subset.antisymm ?_ (subset_inter (hX.trans inter_subset_left) (subset_convexHull ℝ X))
  rintro p ⟨hs, hp⟩
  have hsub : convexHull ℝ X ⊆ O.face S := convexHull_mono hX
  exact extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨hp, site_extreme_of_mem_face he hs (hsub hp)⟩)

theorem hull_inter_hull_of_distinct_cells (hO : O ∈ retainedDisks S)
    (hO' : O' ∈ retainedDisks S) (hne : O ≠ O')
    (hX : X ⊆ O.boundarySites S) (hY : Y ⊆ O'.boundarySites S) :
    convexHull ℝ X ∩ convexHull ℝ Y = convexHull ℝ (X ∩ Y) := by
  refine Set.Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro p ⟨hx, hy⟩
  by_cases hs : p ∈ S
  · exact subset_convexHull ℝ _ ⟨(sites_inter_hull_contacts (retained_empty hO) hX).subset ⟨hs, hx⟩,
      (sites_inter_hull_contacts (retained_empty hO') hY).subset ⟨hs, hy⟩⟩
  have hp : p ∈ O.face S ∩ O'.face S := ⟨convexHull_mono hX hx, convexHull_mono hY hy⟩
  rcases retained_face_inter_cases hO hO' hne with hd | ⟨a, ha, h⟩ | ⟨a, b, he, he', h⟩
  · exact (Set.disjoint_left.mp hd hp.1 hp.2).elim
  · rw [h, mem_singleton_iff] at hp
    exact (hs (hp ▸ ha.1.1)).elim
  rw [h] at hp
  have hz := mem_openSegment_of_ne_left_right (ne_of_mem_of_not_mem he.left_mem.1 hs)
    (ne_of_mem_of_not_mem he.right_mem.1 hs) hp
  obtain ⟨ha, hb⟩ := he.endpoints_mem_of_mem_openSegment hX hx hz
  obtain ⟨ha', hb'⟩ := he'.endpoints_mem_of_mem_openSegment hY hy hz
  exact segment_subset_convexHull (s := X ∩ Y) ⟨ha, ha'⟩ ⟨hb, hb'⟩ hp

namespace EmptyChord

variable (h : EmptyChord S O a b)

include h

theorem common_contacts_of_two (htwo : O.boundarySites S = {a, b})
    (he' : Disjoint (S : Set Pt) O'.openDisk) (hp : p ∈ O'.face S)
    (hz : p ∈ openSegment ℝ a b) :
    O'.boundarySites S ∩ O.boundarySites S = {a, b} := by
  have hm : p ∈ convexHull ℝ (O'.boundarySites S ∩ O.boundarySites S) := by
    rw [← empty_face_inter_face he' h.clear]
    exact ⟨hp, h.in_face hz⟩
  refine eq_of_subset_of_ncard_le (inter_subset_right.trans htwo.subset) ?_
  rw [ncard_pair h.ne]
  refine one_lt_ncard_iff_nontrivial_and_finite.mpr ⟨not_subsingleton_iff.mp ?_,
    (O'.boundarySites_finite S).inter_of_left _⟩
  intro hs
  have hc := convexHull_min (Set.Subset.refl _) hs.convex hm
  exact h.no_site hc.1.1 hz

theorem exists_retained_faceEdge (hn : ¬Collinear ℝ (S : Set Pt))
    (htwo : O.boundarySites S = {a, b}) :
    ∃ O' ∈ retainedDisks S, O'.IsFaceEdge S a b ∧
      {p | liftPlane O p = liftPlane O' p} = (line[ℝ, a, b] : Set Pt) := by
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) a b
  obtain ⟨O', hO', hp⟩ := exists_retained_face hn (O.face_subset_hull S (h.in_face hm))
  have hpair := h.common_contacts_of_two htwo (retained_empty hO') hp hm
  exact ⟨O', hO', isFaceEdge_of_common_pair h.clear h.ne hpair,
    liftPlane_eq_set_of_common_pair hO' h.ne hpair⟩

theorem retained_or_faceEdge (hn : ¬Collinear ℝ (S : Set Pt)) :
    O ∈ retainedDisks S ∨ ∃ O' ∈ retainedDisks S, O'.IsFaceEdge S a b := by
  rcases le_or_gt 3 (O.boundarySites S).ncard with hc | hc
  · exact .inl (mem_retainedDisks.mpr ⟨h.clear, hc⟩)
  have hpair : ({a, b} : Set Pt) = O.boundarySites S :=
    eq_of_subset_of_ncard_le (pair_subset h.left h.right)
      (by rw [ncard_pair h.ne]; exact Nat.le_of_lt_succ hc) (O.boundarySites_finite S)
  obtain ⟨O', hO', hedge, _⟩ := h.exists_retained_faceEdge hn hpair.symm
  exact .inr ⟨O', hO', hedge⟩

end EmptyChord

theorem FiniteMesh.prescribed_in_cell {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D)
    {n : ℕ} (he : s(a, b) ∈ D.prescribed n) :
    ∃ O ∈ retainedDisks (M.sites n), EmptyChord (M.sites n) O a b := by
  obtain ⟨O, h⟩ := M.prescribed_empty C he
  rcases h.retained_or_faceEdge (M.noncollinear n) with hO | ⟨O', hO', hedge⟩
  · exact ⟨O, hO, h⟩
  · exact ⟨O', hO', hedge.ne, hedge.left_mem, hedge.right_mem, retained_empty hO'⟩

end DelaunayChains.MeshLimit
