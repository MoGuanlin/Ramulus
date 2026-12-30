import DelaunayDirect.GPMotion.MovedCommonFace
import DelaunayDirect.GPMotion.FlipTriangulation

noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

variable {S : Finset Pt} {D : DelaunayTriangulation S} {L : LiftPlane}
  {T U : Triangle} {a b c d : S} {q : S → Pt} {z : Pt}

theorem interior_region_nonempty (T : Triangle) : (interior T.region).Nonempty :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_eq_top_iff_not_collinear.mpr T.noncollinear)

theorem exists_edge_of_mem_frontier_region (hz : z ∈ frontier T.region) :
    ∃ x ∈ T.vertices, ∃ y ∈ T.vertices, x ≠ y ∧ z ∈ segment ℝ x y := by
  classical
  have hr : Set.range (Subtype.val : T.vertices → Pt) = (T.vertices : Set Pt) :=
    Subtype.range_val
  let B : AffineBasis T.vertices ℝ Pt := ⟨Subtype.val, affineIndependent_triangle_vertices T,
    by rw [hr]; exact affineSpan_eq_top_iff_not_collinear.mpr T.noncollinear⟩
  have he : T.region = convexHull ℝ (Set.range B) := congrArg (convexHull ℝ) hr.symm
  rw [T.isClosed_region.frontier_eq, he, Set.mem_sdiff, B.interior_convexHull,
    B.convexHull_eq_nonneg_coord, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_forall] at hz
  obtain ⟨hn, i, hi⟩ := hz
  have hzero : B.coord i z = 0 := (le_of_not_gt hi).antisymm (hn i)
  have hcard : (Finset.univ.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_coe, T.card_vertices]
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
  have hs := B.sum_coord_apply_eq_one z
  have hv := B.linear_combination_coord_eq_self z
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, zero_add, hpair,
    Finset.sum_pair hxy] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, zero_smul, zero_add, hpair,
    Finset.sum_pair hxy] at hv
  exact ⟨x, x.property, y, y.property, Subtype.val_injective.ne hxy, _, _, hn x, hn y, hs, hv⟩

theorem disjoint_interior_of_exposed_segment {K : Set Pt} {x y : Pt}
    (hf : IsExposed ℝ K (segment ℝ x y)) : Disjoint (interior K) (segment ℝ x y) := by
  refine Set.disjoint_left.mpr fun p hp hseg => ?_
  have hsub : K ⊆ segment ℝ x y := by
    intro u hu
    have he := AffineMap.lineMap_apply_one (k := ℝ) u p
    obtain ⟨t, ht, hK⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he |>.eventually_mem
      (mem_interior_iff_mem_nhds.mp hp) |>.exists_gt
    apply hf.isExtreme.left_mem_of_mem_openSegment hu hK hseg
    nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) u p, ← image_openSegment]
    exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, ht⟩, he⟩
  rw [← convexHull_pair] at hsub
  exact affineSpan_eq_top_iff_not_collinear.mp
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mp ⟨p, interior_mono hsub hp⟩)
    (collinear_pair ℝ x y)

theorem FlipQuadrilateral.openSegment_subset_interior_moved_union
    (F : FlipQuadrilateral D a b c d T U) (h : PreservesOrientations Subtype.val q) :
    openSegment ℝ (q a) (q c) ⊆
      interior ((h.movedTriangle F.first.mem).region ∪ (h.movedTriangle F.second.mem).region) := by
  let K := (h.movedTriangle F.first.mem).region ∪ (h.movedTriangle F.second.mem).region
  have cv : Convex ℝ K := by
    unfold K
    rw [F.moved_union h]
    exact convex_convexHull ℝ _
  have hi : (interior K).Nonempty :=
    (interior_region_nonempty _).mono (interior_mono Set.subset_union_left)
  have hv : ({q a, q b, q c, q d} : Set Pt) ⊆ K :=
    (subset_convexHull ℝ _).trans (F.moved_union h).symm.subset
  obtain ⟨f, hf, hb, hd⟩ := exists_linearMap_of_sOppSide
    ((h.injective_of_triangulation D).ne F.first.ne) (F.moved_sOppSide h)
  have hcl : q b ∈ closure (interior K) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure (hv (by simp))
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.mp hcl _
    (isOpen_lt (continuous_const (y := f (q a))) f.toContinuousLinearMap.continuous) hb
  obtain ⟨r, hr, hw⟩ := (sOppSide_of_lt_of_lt hf hd hp).exists_sbtw
  have hr' := cv.openSegment_self_interior_subset_interior (hv (by simp : q d ∈ _)) hp'
    (mem_openSegment_of_ne_left_right hw.ne_left.symm hw.ne_right.symm hw.wbtw.mem_segment)
  refine (openSegment_subset_union _ _ (mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr)).trans
    (Set.insert_subset hr' (Set.union_subset ?_ ?_))
  · exact cv.openSegment_self_interior_subset_interior (hv (by simp)) hr'
  · exact cv.openSegment_interior_self_subset_interior hr' (hv (by simp))

namespace PreservesOrientations

variable (h : PreservesOrientations (Subtype.val : S → Pt) q)
include h

theorem exists_flipQuadrilateral_of_mem_frontier_movedTriangle (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L)
    (hz : z ∈ frontier (h.movedTriangle (polygonTriangles_subset D L hT)).region)
    (hi : z ∈ interior (convexHull ℝ (movedVertices q (L.contacts S)))) :
    ∃ U ∈ polygonTriangles D L, ∃ a b c d : S, FlipQuadrilateral D a b c d T U ∧
      z ∈ openSegment ℝ (q a) (q c) := by
  have hoff : z ∉ movedVertices q (L.contacts S) := by
    have he := h.extremePoints_movedVertices D hL
    exact fun hv => Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi (he.symm.subset hv)
  obtain ⟨x, hx, y, hy, hxy, hseg⟩ := exists_edge_of_mem_frontier_region hz
  rw [← Finset.mem_coe, h.vertices_movedTriangle] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨c, hc, rfl⟩ := hy
  have hac := ne_of_apply_ne q hxy
  obtain ⟨ht, hA⟩ := mem_polygonTriangles.mp hT
  obtain ⟨_, t⟩ := exists_incidentTriangle hac (mem_incidentTriangles.mpr ⟨ht, ha, hc⟩)
  have hd : L.IsDiagonal S a c := by
    apply (LiftPlane.isDiagonal_iff_not_isSide hL (hA ha) (hA hc)
      (Subtype.val_injective.ne hac)).mpr
    intro hs
    have hf := (h.isSide_iff_isExposed hL (hA ha) (hA hc) hac).mp hs
    exact Set.disjoint_left.mp (disjoint_interior_of_exposed_segment hf) hi hseg
  have ho := (optionalGraph_adj_iff_isDiagonal_of_contacts D t.adj hL hd.left hd.right).mpr hd
  obtain ⟨U, hU, hne⟩ := t.exists_other
    (openSegment_subset_interior_of_optionalGraph_adj D ho (midpoint_mem_openSegment _ _))
  obtain ⟨hu, ha', hc'⟩ := mem_incidentTriangles.mp hU
  have hU' : U ∈ polygonTriangles D L :=
    (mem_restrictToPolygon_iff D hL).mpr ⟨hu, hd.trianglePlane_eq D hu ha' hc'⟩
  have hzu : z ∈ (h.movedTriangle hu).region := by
    rw [h.region_movedTriangle]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_movedVertices q ha'))
      (subset_convexHull ℝ _ (mem_movedVertices q hc')) hseg
  rw [(h.movedTriangle ht).isClosed_region.frontier_eq] at hz
  exact ⟨U, hU', h.exists_flipQuadrilateral_of_mem_moved_inter hL hT hU' hne ⟨hz.1, hzu⟩ hoff⟩

theorem region_subset_union_movedTriangles {A : Finset Triangle} (hA : A ⊆ D.triangles)
    (hT : T ∈ A) :
    (h.movedTriangle (hA hT)).region ⊆ ⋃ X ∈ h.movedTriangles hA, X.region :=
  fun _ hz => Set.mem_iUnion₂.mpr ⟨_, (h.mem_movedTriangles hA).mpr ⟨T, hT, rfl⟩, hz⟩

theorem mem_interior_union_moved_polygonTriangles (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L)
    (hz : z ∈ (h.movedTriangle (polygonTriangles_subset D L hT)).region)
    (hi : z ∈ interior (convexHull ℝ (movedVertices q (L.contacts S)))) :
    z ∈ interior (⋃ X ∈ h.movedTriangles (polygonTriangles_subset D L), X.region) := by
  have ht := h.region_subset_union_movedTriangles (polygonTriangles_subset D L) hT
  by_cases hin : z ∈ interior (h.movedTriangle (polygonTriangles_subset D L hT)).region
  · exact interior_mono ht hin
  obtain ⟨U, hU, a, b, c, d, F, hseg⟩ :=
    h.exists_flipQuadrilateral_of_mem_frontier_movedTriangle hL hT ⟨subset_closure hz, hin⟩ hi
  have hu := h.region_subset_union_movedTriangles (polygonTriangles_subset D L) hU
  exact interior_mono (Set.union_subset ht hu) (F.openSegment_subset_interior_moved_union h hseg)

theorem moved_polygon_eq_union_triangles (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S) :
    convexHull ℝ (movedVertices q (L.contacts S)) =
      ⋃ X ∈ h.movedTriangles (polygonTriangles_subset D L), X.region := by
  let V := movedVertices q (L.contacts S)
  let R := ⋃ X ∈ h.movedTriangles (polygonTriangles_subset D L), X.region
  have hsub : R ⊆ convexHull ℝ V := Set.iUnion₂_subset fun X hX =>
    convexHull_mono (h.vertices_subset_moved_polygonTriangles D L X hX)
  have hcl : IsClosed R := isClosed_biUnion_finset fun X _ => X.isClosed_region
  obtain ⟨T, hT⟩ := (restrictToPolygon D hL).nonempty
  have hne : (interior R).Nonempty := (interior_region_nonempty _).mono
    (interior_mono (h.region_subset_union_movedTriangles (polygonTriangles_subset D L) hT))
  have cv := convex_convexHull ℝ V
  have hcov : interior (convexHull ℝ V) ⊆ interior R := by
    refine cv.interior.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      (hne.mono (Set.subset_inter (interior_mono hsub) (Set.Subset.refl _))) ?_
    rintro z ⟨hz, hi⟩
    have hz' : z ∈ R := closure_minimal interior_subset hcl hz
    obtain ⟨X, hX, hzX⟩ := Set.mem_iUnion₂.mp hz'
    obtain ⟨U, hU, rfl⟩ := (h.mem_movedTriangles _).mp hX
    exact h.mem_interior_union_moved_polygonTriangles hL hU hzX hi
  refine Set.Subset.antisymm (subset_closure.trans ?_) hsub
  rw [← cv.closure_interior_eq_closure_of_nonempty_interior (hne.mono (interior_mono hsub))]
  exact closure_minimal (hcov.trans interior_subset) hcl

def movedPolygonTriangulation (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S) :
    PolygonTriangulation (movedVertices q (L.contacts S)) where
  triangles := h.movedTriangles (polygonTriangles_subset D L)
  vertices_subset := h.vertices_subset_moved_polygonTriangles D L
  cover := by
    intro z hz
    rw [h.moved_polygon_eq_union_triangles D hL] at hz
    simpa only [Set.mem_iUnion, exists_prop] using hz
  common_face := h.common_face_moved_polygonTriangles D hL

theorem mem_movedPolygonTriangulation (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    {X : Triangle} :
    X ∈ (h.movedPolygonTriangulation D hL).triangles ↔
      ∃ (T : Triangle) (hT : T ∈ polygonTriangles D L),
        h.movedTriangle (polygonTriangles_subset D L hT) = X :=
  h.mem_movedTriangles _

theorem mem_movedPolygonTriangulation_iff_vertices (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S) {X : Triangle} :
    X ∈ (h.movedPolygonTriangulation D hL).triangles ↔
      ∃ T ∈ polygonTriangles D L, (X.vertices : Set Pt) = movedVertices q T.vertices := by
  rw [h.mem_movedPolygonTriangulation]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, h.vertices_movedTriangle _⟩
  · rintro ⟨T, hT, he⟩
    refine ⟨T, hT, triangle_eq_of_vertices_eq (Finset.coe_injective ?_)⟩
    rw [h.vertices_movedTriangle, he]

theorem movedTriangle_mem_movedPolygonTriangulation_iff (hL : L ∈ polygonPlanes S)
    (hT : T ∈ D.triangles) :
    h.movedTriangle hT ∈ (h.movedPolygonTriangulation D hL).triangles ↔ trianglePlane T = L := by
  rw [movedPolygonTriangulation, h.movedTriangle_mem_movedTriangles_iff]
  exact (mem_restrictToPolygon_iff D hL).trans (and_iff_right hT)

theorem exists_moved_polygon_triangle (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (hz : z ∈ convexHull ℝ (movedVertices q (L.contacts S))) :
    ∃ (T : Triangle) (hT : T ∈ polygonTriangles D L),
      z ∈ (h.movedTriangle (polygonTriangles_subset D L hT)).region := by
  obtain ⟨X, hX, hzX⟩ := (h.movedPolygonTriangulation D hL).cover z hz
  obtain ⟨T, hT, rfl⟩ := (h.mem_movedPolygonTriangulation D hL).mp hX
  exact ⟨T, hT, hzX⟩

theorem movedPolygonTriangulation_of_ncard_eq_three (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S) (h3 : (L.contacts S).ncard = 3) :
    ∃ (T : Triangle) (hT : T ∈ D.triangles), (T.vertices : Set Pt) = L.contacts S ∧
      (h.movedPolygonTriangulation D hL).triangles = {h.movedTriangle hT} ∧
      (h.movedTriangle hT).region = convexHull ℝ (movedVertices q (L.contacts S)) := by
  have full (U : Triangle) (hU : U ∈ polygonTriangles D L) :
      (U.vertices : Set Pt) = L.contacts S :=
    Set.eq_of_subset_of_ncard_le (mem_polygonTriangles.mp hU).2
      (by rw [h3, Set.ncard_coe_finset, U.card_vertices])
      (S.finite_toSet.subset (L.contacts_subset S))
  obtain ⟨T, hT⟩ := (restrictToPolygon D hL).nonempty
  refine ⟨T, polygonTriangles_subset D L hT, full T hT, ?_, ?_⟩
  · refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(h.mem_movedPolygonTriangulation D hL).mpr ⟨T, hT, rfl⟩, ?_⟩
    intro X hX
    obtain ⟨U, hU, rfl⟩ := (h.mem_movedPolygonTriangulation D hL).mp hX
    exact (h.movedTriangle_eq_iff _ _).mpr
      (triangle_eq_of_vertices_eq (Finset.coe_injective ((full U hU).trans (full T hT).symm)))
  · rw [h.region_movedTriangle, full T hT]

end PreservesOrientations

theorem eventually_movedPolygonTriangulations_parabolaMotion (D : DelaunayTriangulation S)
    {m : ℕ} (e : S ≃ Fin m) (w : S → Pt) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ L ∈ polygonPlanes S,
      let q := parabolaMotion e Subtype.val w τ
      ∃! P : PolygonTriangulation (movedVertices q (L.contacts S)),
        ∀ X, X ∈ P.triangles ↔
          ∃ T ∈ polygonTriangles D L, (X.vertices : Set Pt) = movedVertices q T.vertices := by
  filter_upwards [eventually_preservesOrientations_parabolaMotion e Subtype.val w] with τ h
  intro L hL
  refine ⟨h.movedPolygonTriangulation D hL, fun _ =>
    h.mem_movedPolygonTriangulation_iff_vertices D hL, ?_⟩
  intro P hP
  exact PolygonTriangulation.ext (Finset.ext fun X =>
    (hP X).trans (h.mem_movedPolygonTriangulation_iff_vertices D hL).symm)

end DelaunayDirect.GPMotion
