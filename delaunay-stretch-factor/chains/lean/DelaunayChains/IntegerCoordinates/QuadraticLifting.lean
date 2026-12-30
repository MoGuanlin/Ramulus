import DelaunayChains.Basic.GeneralPosition
import DelaunayChains.IntegerCoordinates.LowerFaces

namespace DelaunayChains.IntegerCoordinates
open Finset

variable {S : Finset Pt} {T U : Triangle} {O : Disk} {p : Pt}

theorem mem_vertices_of_on_circle (gp : GeneralPosition S) (ht : T.vertices ⊆ S)
    (hp : p ∈ S) (hon : p ∈ T.circumdisk.circle) : p ∈ T.vertices := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.mp T.card_vertices
  have ha : a ∈ T.vertices := by simp [he]
  have hb : b ∈ T.vertices := by simp [he]
  have hc : c ∈ T.vertices := by simp [he]
  by_contra hn
  exact gp.2 _ a (ht ha) b (ht hb) c (ht hc) p hp hab hac (ne_of_mem_of_not_mem ha hn)
    hbc (ne_of_mem_of_not_mem hb hn) (ne_of_mem_of_not_mem hc hn)
    ⟨T.on_circle ha, T.on_circle hb, T.on_circle hc, hon⟩

theorem EmptyTriple.vertex_of_mem (ht : EmptyTriple S T) (hp : p ∈ S) (hz : p ∈ T.region) :
    p ∈ T.vertices := by
  have hsub : T.region ⊆ T.circumdisk.closedDisk :=
    convexHull_min (fun _ h => Metric.sphere_subset_closedBall (T.on_circle h))
      (convex_closedBall _ _)
  have hon : p ∈ T.circumdisk.circle := (T.circumdisk.mem_circle p).mpr
    (((T.circumdisk.mem_closedDisk p).mp (hsub hz)).antisymm
      (le_of_not_gt fun h => ht.2 p hp ((T.circumdisk.mem_openDisk p).mpr h)))
  exact extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨hz, StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ hon⟩)

private theorem contact (gp : GeneralPosition S) (ht : EmptyTriple S T) {X : Set Pt}
    (hx : X ⊆ S) (hon : X ⊆ O.circle) (ho : ∀ p ∈ S, p ∉ O.openDisk) :
    ∃ E, IsExposed ℝ (convexHull ℝ X) E ∧ convexHull ℝ X ∩ T.region ⊆ E ∧
      X ∩ E ⊆ (T.vertices : Set Pt) := by
  have cmp (A B : Disk) {Y : Set Pt} (hy : Y ⊆ S) (ha : Y ⊆ A.circle)
      (hb : ∀ p ∈ S, p ∉ B.openDisk) : convexHull ℝ Y ⊆ {p | A.power p ≤ B.power p} :=
    convexHull_min (fun p hp => ((A.power_eq_zero_iff p).mpr (ha hp)).le.trans
      (le_of_not_gt fun h => hb p (hy hp) ((B.power_neg_iff p).mp h))) (A.convex_power_le B)
  have hl := cmp O T.circumdisk hx hon ht.2
  have hr := cmp T.circumdisk O (coe_subset.mpr ht.1) T.on_circle ho
  refine ⟨_, ChainReduction.isExposed_zero_of_nonpos (O.powerDiff T.circumdisk)
    (fun _ h => sub_nonpos.mpr (hl h)), fun _ h => ⟨h.1, sub_eq_zero.mpr
      (le_antisymm (hl h.1) (hr h.2))⟩, ?_⟩
  rintro p ⟨hp, _, he⟩
  exact mem_vertices_of_on_circle gp ht.1 (hx hp) ((T.circumdisk.power_eq_zero_iff p).mp
    ((sub_eq_zero.mp he).symm.trans ((O.power_eq_zero_iff p).mpr (hon hp))))

theorem emptyTriple_common_face (gp : GeneralPosition S) (ht : EmptyTriple S T)
    (hu : EmptyTriple S U) :
    T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ U.vertices) := by
  obtain ⟨E, he, hsub, hv⟩ := contact gp hu (coe_subset.mpr ht.1) T.on_circle ht.2
  have hc := convex_convexHull ℝ (T.vertices : Set Pt)
  have hcut := ChainReduction.convexHull_inter_of_isExtreme hc (he.convex hc) he.isExtreme
    (subset_convexHull ℝ _)
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  exact (Set.subset_inter Set.inter_subset_left hsub).trans (hcut.subset.trans
    (convexHull_mono (Set.subset_inter Set.inter_subset_left hv)))

variable (gp : GeneralPosition S) (D : DelaunayTriangulation S)
include gp

private theorem force_vertices {X : Set Pt} (hx : X ⊆ S) (hon : X ⊆ O.circle)
    (ho : ∀ p ∈ S, p ∉ O.openDisk) {z : Pt} (hz : z ∈ convexHull ℝ X)
    (hfull : ∀ E, IsExtreme ℝ (convexHull ℝ X) E → z ∈ E → X ⊆ E) :
    ∃ T ∈ D.triangles, X ⊆ (T.vertices : Set Pt) := by
  obtain ⟨T, ht, hz'⟩ := D.cover _ (convexHull_mono hx hz)
  obtain ⟨E, he, hs, hv⟩ := contact gp ⟨D.vertices_subset T ht, D.empty_disk T ht⟩ hx hon ho
  exact ⟨T, ht, fun _ h => hv ⟨h, hfull E he.isExtreme (hs ⟨hz, hz'⟩) h⟩⟩

theorem mem_triangles_iff : T ∈ D.triangles ↔ EmptyTriple S T := by
  classical
  refine ⟨fun h => ⟨D.vertices_subset T h, D.empty_disk T h⟩, fun h => ?_⟩
  obtain ⟨a, b, c, _, _, _, he⟩ := card_eq_three.mp T.card_vertices
  have ha := T.vertex_mem_region (p := a) (by simp [he])
  have hb := T.vertex_mem_region (p := b) (by simp [he])
  have hc := T.vertex_mem_region (p := c) (by simp [he])
  have cv := convex_convexHull ℝ (T.vertices : Set Pt)
  have hm := cv.midpoint_mem hb hc
  obtain ⟨U, hu, hs⟩ := force_vertices gp D (coe_subset.mpr h.1) T.on_circle h.2
    (cv.midpoint_mem ha hm) (by
      intro E hE hz
      have hm' := hE.right_mem_of_mem_openSegment ha hm hz (midpoint_mem_openSegment ..)
      simp only [he, coe_insert, coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hE.left_mem_of_mem_openSegment ha hm hz (midpoint_mem_openSegment ..),
        hE.left_mem_of_mem_openSegment hb hc hm' (midpoint_mem_openSegment ..),
        hE.right_mem_of_mem_openSegment hb hc hm' (midpoint_mem_openSegment ..)⟩)
  have htu := vertices_injective (eq_of_subset_of_card_le (coe_subset.mp hs)
    (by rw [U.card_vertices, T.card_vertices]))
  exact htu.symm ▸ hu

theorem adj_of_empty_circle {u v : S} (hne : u ≠ v) (hu : u.val ∈ O.circle)
    (hv : v.val ∈ O.circle) (hstrict : ∀ p ∈ S, p ≠ u.val → p ≠ v.val → p ∉ O.closedDisk) :
    D.graph.Adj u v := by
  have ho (p : Pt) (hp : p ∈ S) : p ∉ O.openDisk := by
    intro h
    have off := ((O.power_neg_iff p).mpr h).ne
    exact hstrict p hp (by rintro rfl; exact off ((O.power_eq_zero_iff _).mpr hu))
      (by rintro rfl; exact off ((O.power_eq_zero_iff _).mpr hv)) (Metric.ball_subset_closedBall h)
  have hx : ({u.val, v.val} : Set Pt) ⊆ S := Set.pair_subset u.property v.property
  have ha := subset_convexHull ℝ _ (Set.mem_insert u.val {v.val})
  have hb := subset_convexHull ℝ _ (Set.mem_insert_of_mem u.val (Set.mem_singleton v.val))
  obtain ⟨T, ht, hs⟩ := force_vertices gp D hx (Set.pair_subset hu hv) ho
    ((convex_convexHull ℝ _).midpoint_mem ha hb) (by
      intro E hE hm
      exact Set.pair_subset (hE.left_mem_of_mem_openSegment ha hb hm (midpoint_mem_openSegment ..))
        (hE.right_mem_of_mem_openSegment ha hb hm (midpoint_mem_openSegment ..)))
  exact ⟨hne, T, ht, Set.pair_subset_iff.mp hs⟩

noncomputable def gpDelaunay (hcard : 3 ≤ S.card) : DelaunayTriangulation S := by
  have hs : affineSpan ℝ (S : Set Pt) = ⊤ := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hcard
    have hi := affineIndependent_iff_not_collinear_set.mpr (gp.1 a ha b hb c hc hab hac hbc)
    have he := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    refine top_unique (he ▸ affineSpan_mono ℝ ?_)
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    exact Set.insert_subset_iff.mpr ⟨ha, Set.pair_subset hb hc⟩
  let F := (emptyTriples_finite S).toFinset
  have mem (T : Triangle) : T ∈ F ↔ EmptyTriple S T := Set.Finite.mem_toFinset _
  have cover (p) (hp : p ∈ convexHull ℝ (S : Set Pt)) : ∃ T ∈ F, p ∈ T.region := by
    simpa only [mem] using emptyTriple_cover hs hp
  have hne : F.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨A, hA, _⟩ := cover a (subset_convexHull ℝ _ ha)
    exact ⟨A, hA⟩
  refine ⟨F, hne, fun T h => ((mem T).mp h).1, ?_, cover, fun T h U k =>
    emptyTriple_common_face gp ((mem T).mp h) ((mem U).mp k), fun T h => ((mem T).mp h).2⟩
  intro p hp
  obtain ⟨T, ht, hz⟩ := cover p (subset_convexHull ℝ _ hp)
  exact ⟨T, ht, ((mem T).mp ht).vertex_of_mem hp hz⟩

theorem delaunay_unique (D' : DelaunayTriangulation S) : D = D' := by
  have he : D.triangles = D'.triangles := Finset.ext fun _ =>
    (mem_triangles_iff gp D).trans (mem_triangles_iff gp D').symm
  cases D
  cases D'
  congr

theorem existsUnique_delaunay (hcard : 3 ≤ S.card) :
    ∃! D : DelaunayTriangulation S, ∀ T, T ∈ D.triangles ↔ EmptyTriple S T :=
  ⟨gpDelaunay gp hcard, fun _ => mem_triangles_iff gp _, fun D _ => delaunay_unique gp D _⟩

end DelaunayChains.IntegerCoordinates
