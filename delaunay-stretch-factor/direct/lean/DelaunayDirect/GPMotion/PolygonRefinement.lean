module

public import DelaunayDirect.GPMotion.PolygonSides
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion
open LiftPlane

variable {T U : Triangle} {L M : LiftPlane}

section TrianglePlane

variable {S : Set Pt}

def trianglePlane (T : Triangle) : LiftPlane :=
  radial T.circumdisk.center T.circumdisk.radius

theorem trianglePlane_below_iff :
    (trianglePlane T).Below S ↔ ∀ p ∈ S, p ∉ T.circumdisk.openDisk := by
  rw [trianglePlane, radial_below_iff _ _ T.circumdisk.radius_pos.le]
  simp only [Disk.mem_openDisk, not_lt]

theorem trianglePlane_contacts (T : Triangle) (S : Set Pt) :
    (trianglePlane T).contacts S = S ∩ T.circumdisk.circle := by
  ext p
  rw [trianglePlane, mem_radial_contacts _ _ T.circumdisk.radius_pos.le,
    Set.mem_inter_iff, Disk.mem_circle]

theorem vertices_subset_trianglePlane_contacts (hT : (T.vertices : Set Pt) ⊆ S) :
    (T.vertices : Set Pt) ⊆ (trianglePlane T).contacts S := by
  rw [trianglePlane_contacts]
  exact Set.subset_inter hT T.on_circle

theorem LiftPlane.eq_trianglePlane_of_vertices_subset
    (hT : (T.vertices : Set Pt) ⊆ L.contacts S) : L = trianglePlane T := by
  let A := (T.vertices : Set Pt)
  have hR := vertices_subset_trianglePlane_contacts (T := T) (Set.Subset.refl A)
  have hL : L.Below A := fun _ hp => (hT hp).2.le
  have hR' : (trianglePlane T).Below A := fun _ hp => (hR hp).2.le
  have common {p : Pt} (hp : p ∈ A) : p ∈ L.contacts A ∩ (trianglePlane T).contacts A :=
    ⟨⟨hp, (hT hp).2⟩, hR hp⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp
    (show 2 < T.vertices.card by rw [T.card_vertices]; decide)
  exact eq_of_three_contacts hL hR' (common ha) (common hb) (common hc) hab hac hbc

theorem trianglePlane_mem_polygonPlanes_iff (hT : (T.vertices : Set Pt) ⊆ S) :
    trianglePlane T ∈ polygonPlanes S ↔ ∀ p ∈ S, p ∉ T.circumdisk.openDisk := by
  refine ⟨fun h => trianglePlane_below_iff.mp h.1, fun he => ?_⟩
  have h := vertices_subset_trianglePlane_contacts hT
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp
    (show 2 < T.vertices.card by rw [T.card_vertices]; decide)
  exact ⟨trianglePlane_below_iff.mpr he, a, b, c, h ha, h hb, h hc, hab, hac, hbc⟩

theorem empty_disk_iff_exists_polygonPlane (hT : (T.vertices : Set Pt) ⊆ S) :
    (∀ p ∈ S, p ∉ T.circumdisk.openDisk) ↔
      ∃ L ∈ polygonPlanes S, (T.vertices : Set Pt) ⊆ L.contacts S := by
  refine ⟨fun he => ⟨_, (trianglePlane_mem_polygonPlanes_iff hT).mpr he,
    vertices_subset_trianglePlane_contacts hT⟩, ?_⟩
  rintro ⟨L, hL, hsub⟩
  rw [← trianglePlane_below_iff, ← eq_trianglePlane_of_vertices_subset hsub]
  exact hL.1

theorem LiftPlane.region_subset_contactHull_iff (hL : L.Below S)
    (hT : (T.vertices : Set Pt) ⊆ S) :
    T.region ⊆ L.contactHull S ↔ (T.vertices : Set Pt) ⊆ L.contacts S :=
  ⟨fun h _ hp => (site_mem_convexHull_iff hL (Set.Subset.refl _) (hT hp)).mp
    (h (T.vertex_mem_region hp)), fun h => convexHull_mono h⟩

theorem existsUnique_polygonPlane_of_empty_disk (hT : (T.vertices : Set Pt) ⊆ S)
    (he : ∀ p ∈ S, p ∉ T.circumdisk.openDisk) :
    ∃! L : LiftPlane, L ∈ polygonPlanes S ∧ T.region ⊆ L.contactHull S := by
  refine ⟨trianglePlane T, ⟨(trianglePlane_mem_polygonPlanes_iff hT).mpr he,
    convexHull_mono (vertices_subset_trianglePlane_contacts hT)⟩, ?_⟩
  rintro L ⟨hL, hr⟩
  exact eq_trianglePlane_of_vertices_subset ((region_subset_contactHull_iff hL.1 hT).mp hr)

end TrianglePlane

section CommonFaces

variable {S A B : Set Pt}

theorem LiftPlane.hull_inter_hull_of_ne (hL : L.Below S) (hM : M.Below S) (hne : L ≠ M)
    (hA : A ⊆ L.contacts S) (hB : B ⊆ M.contacts S) :
    convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx, hy⟩
  have hx' := (hull_inter_contacts hL hM hA).subset ⟨hx, convexHull_mono hB hy⟩
  have hy' := (hull_inter_contacts hM hL hB).subset ⟨hy, convexHull_mono hA hx⟩
  rcases (A ∩ M.contacts S).subsingleton_or_nontrivial with hs | ⟨a, ha, b, hb, hab⟩
  · rcases hs.eq_empty_or_singleton with h | ⟨p, h⟩
    · rw [h, convexHull_empty] at hx'
      exact (Set.notMem_empty x hx').elim
    · rw [h, convexHull_singleton, Set.mem_singleton_iff] at hx'
      subst x
      have hp := h.symm.subset (Set.mem_singleton p)
      exact subset_convexHull ℝ _ ⟨hp.1, (site_mem_convexHull_iff hM hB hp.2.1).mp hy⟩
  · have hpair := contacts_inter_eq_pair hL hM hne ⟨hA ha.1, ha.2⟩ ⟨hA hb.1, hb.2⟩ hab
    have hsub := hpair.subset.trans (Set.pair_subset ha.1 hb.1)
    refine convexHull_mono ?_ hy'
    exact fun _ hz => ⟨hsub ⟨hz.2, hB hz.1⟩, hz.1⟩

theorem triangle_common_face_of_distinct_polygons (hL : L ∈ polygonPlanes S)
    (hM : M ∈ polygonPlanes S) (hne : L ≠ M) (hT : (T.vertices : Set Pt) ⊆ L.contacts S)
    (hU : (U.vertices : Set Pt) ⊆ M.contacts S) :
    T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt)) :=
  hull_inter_hull_of_ne hL.1 hM.1 hne hT hU

end CommonFaces

namespace LiftPlane

variable {S : Set Pt}

theorem interior_contactHull_nonempty (hL : L ∈ polygonPlanes S) :
    (interior (L.contactHull S)).Nonempty := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hL.2
  refine interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_eq_top_iff_not_collinear.mpr fun hcol => ?_)
  exact triple_noncollinear hL.1 ha hb hc hab hac hbc
    (hcol.subset (Set.insert_subset ha (Set.pair_subset hb hc)))

theorem eq_of_mem_interior_contactHull (hL : L ∈ polygonPlanes S) (hM : M.Below S)
    {x : Pt} (hx : x ∈ interior (L.contactHull S)) (hxM : x ∈ M.contactHull S) : L = M := by
  have hf := (common_exposed_face hL.1 hM).1.isExtreme
  refine eq_of_contactHull_subset hL hM fun p hp => ?_
  have he := AffineMap.lineMap_apply_one (k := ℝ) p x
  obtain ⟨t, ht, htL⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he |>.eventually_mem
    (mem_interior_iff_mem_nhds.mp hx) |>.exists_gt
  have hs : x ∈ openSegment ℝ p (AffineMap.lineMap p x t) := by
    nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) p x, ← image_openSegment]
    exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, ht⟩, he⟩
  exact (hf.left_mem_of_mem_openSegment hp htL ⟨interior_subset hx, hxM⟩ hs).2

end LiftPlane

variable {S : Finset Pt}

theorem triangle_refines_polygon (D : DelaunayTriangulation S) (hT : T ∈ D.triangles) :
    ∃! L : LiftPlane, L ∈ polygonPlanes S ∧ T.region ⊆ L.contactHull S :=
  existsUnique_polygonPlane_of_empty_disk (D.vertices_subset T hT) (D.empty_disk T hT)

def LiftPlane.contactSites (L : LiftPlane) (S : Finset Pt) : Finset Pt :=
  (S.finite_toSet.subset (L.contacts_subset S)).toFinset

@[simp] theorem LiftPlane.coe_contactSites (L : LiftPlane) (S : Finset Pt) :
    (L.contactSites S : Set Pt) = L.contacts S :=
  Set.Finite.coe_toFinset _

@[simp] theorem LiftPlane.mem_contactSites {p : Pt} :
    p ∈ L.contactSites S ↔ p ∈ L.contacts S :=
  Set.Finite.mem_toFinset _

def polygonTriangles (D : DelaunayTriangulation S) (L : LiftPlane) : Finset Triangle :=
  (D.triangles.finite_toSet.sep fun T => (T.vertices : Set Pt) ⊆ L.contacts S).toFinset

@[simp] theorem mem_polygonTriangles {D : DelaunayTriangulation S} :
    T ∈ polygonTriangles D L ↔ T ∈ D.triangles ∧ (T.vertices : Set Pt) ⊆ L.contacts S :=
  Set.Finite.mem_toFinset _

theorem polygon_eq_union_triangles (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S) :
    L.contactHull S = ⋃ T ∈ polygonTriangles D L, T.region := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun _ h =>
    convexHull_mono (mem_polygonTriangles.mp h).2)
  have hd := (convex_convexHull ℝ (L.contacts S)).closure_interior_eq_closure_of_nonempty_interior
    (interior_contactHull_nonempty hL)
  refine subset_closure.trans ?_
  rw [contactHull, ← hd]
  refine closure_minimal ?_ (isClosed_biUnion_finset fun T _ => T.isClosed_region)
  intro x hx
  obtain ⟨T, hT, ht⟩ := D.cover x (convexHull_mono (L.contacts_subset S) (interior_subset hx))
  obtain ⟨M, ⟨hM, hsub⟩, _⟩ := triangle_refines_polygon D hT
  have he := eq_of_mem_interior_contactHull hL hM.1 hx (hsub ht)
  have hv := (region_subset_contactHull_iff hM.1 (D.vertices_subset T hT)).mp hsub
  exact Set.mem_iUnion₂.mpr ⟨T, mem_polygonTriangles.mpr ⟨hT, he.symm ▸ hv⟩, ht⟩

theorem exists_polygon_triangle (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    {x : Pt} (hx : x ∈ L.contactHull S) : ∃ T ∈ polygonTriangles D L, x ∈ T.region := by
  rw [polygon_eq_union_triangles D hL] at hx
  simpa only [Set.mem_iUnion, exists_prop] using hx

def restrictToPolygon (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S) :
    DelaunayTriangulation (L.contactSites S) where
  triangles := polygonTriangles D L
  nonempty := by
    obtain ⟨x, hx⟩ := interior_contactHull_nonempty hL
    obtain ⟨T, hT, _⟩ := exists_polygon_triangle D hL (interior_subset hx)
    exact ⟨T, hT⟩
  vertices_subset := by
    intro T hT
    rw [← Finset.coe_subset, coe_contactSites]
    exact (mem_polygonTriangles.mp hT).2
  uses_sites := by
    intro p hp
    have hc := mem_contactSites.mp hp
    obtain ⟨T, hT, ht⟩ := exists_polygon_triangle D hL (subset_convexHull ℝ _ hc)
    exact ⟨T, hT, (site_mem_convexHull_iff hL.1 (mem_polygonTriangles.mp hT).2 hc.1).mp ht⟩
  cover := by
    rw [coe_contactSites]
    exact fun _ hx => exists_polygon_triangle D hL hx
  common_face := fun T hT U hU =>
    D.common_face T (mem_polygonTriangles.mp hT).1 U (mem_polygonTriangles.mp hU).1
  empty_disk := fun T hT p hp =>
    D.empty_disk T (mem_polygonTriangles.mp hT).1 p (mem_contactSites.mp hp).1

theorem mem_restrictToPolygon_iff (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S) :
    T ∈ (restrictToPolygon D hL).triangles ↔ T ∈ D.triangles ∧ trianglePlane T = L := by
  change T ∈ polygonTriangles D L ↔ _
  rw [mem_polygonTriangles]
  refine and_congr_right fun hT => ⟨fun h => (eq_trianglePlane_of_vertices_subset h).symm, ?_⟩
  intro he
  rw [← he]
  exact vertices_subset_trianglePlane_contacts (D.vertices_subset T hT)

theorem forcedGraph_adj_iff_polygon_side (D : DelaunayTriangulation S) {u v : S} :
    (forcedGraph (Subtype.val : S → Pt)).Adj u v ↔ ∃ L : LiftPlane, L.IsSide S u v := by
  have hr : Set.range (Subtype.val : S → Pt) = (S : Set Pt) := Subtype.range_val
  have hnc : ¬Collinear ℝ (Set.range (Subtype.val : S → Pt)) := by
    rw [hr]
    exact D.noncollinear
  rw [forcedGraph_adj_iff_isSide Subtype.val_injective hnc, hr]

theorem LiftPlane.IsSide.adj {p q : Pt} (h : L.IsSide S p q) (D : DelaunayTriangulation S) :
    D.graph.Adj ⟨p, h.left.1⟩ ⟨q, h.right.1⟩ :=
  forcedGraph_le D ((forcedGraph_adj_iff_polygon_side D).mpr ⟨L, h⟩)

theorem LiftPlane.IsSide.exists_triangle {p q : Pt} (h : L.IsSide S p q)
    (D : DelaunayTriangulation S) :
    ∃ T ∈ polygonTriangles D L, p ∈ T.vertices ∧ q ∈ T.vertices := by
  obtain ⟨M, hM, hpair⟩ := h.exists_two_contacts S.finite_toSet
  obtain ⟨T, hT, ht⟩ := exists_polygon_triangle D h.polygon
    (h.exposed.subset (midpoint_mem_segment _ _))
  have he := inter_contacts_eq_pair_of_midpoint h.polygon.1 hM
    (mem_polygonTriangles.mp hT).2 h.ne hpair ht
  obtain ⟨hp, hq⟩ := Set.pair_subset_iff.mp he.symm.subset
  exact ⟨T, hT, hp.1, hq.1⟩

theorem LiftPlane.IsSide.site_notMem_openSegment {S : Set Pt} {p q x : Pt}
    (h : L.IsSide S p q) (hx : x ∈ S) : x ∉ openSegment ℝ p q :=
  LiftPlane.site_notMem_openSegment h.polygon.1 h.left h.right h.ne hx

theorem site_notMem_openSegment_of_adj (D : DelaunayTriangulation S) {u v : S}
    (h : D.graph.Adj u v) {x : Pt} (hx : x ∈ S) : x ∉ openSegment ℝ (u : Pt) (v : Pt) := by
  obtain ⟨hne, T, hT, hu, hv⟩ := h
  obtain ⟨hL, hsub⟩ := triangle_support D hT
  exact site_notMem_openSegment hL (hsub hu) (hsub hv) (Subtype.val_injective.ne hne) hx

end DelaunayDirect.GPMotion
