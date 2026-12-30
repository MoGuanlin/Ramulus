module

public import DelaunayDirect.GPMotion.PolygonRefinement

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion
open LiftPlane

@[ext] structure PolygonTriangulation (V : Set Pt) where
  triangles : Finset Triangle
  vertices_subset : ∀ T ∈ triangles, (T.vertices : Set Pt) ⊆ V
  cover : ∀ x ∈ convexHull ℝ V, ∃ T ∈ triangles, x ∈ T.region
  common_face : ∀ T ∈ triangles, ∀ U ∈ triangles,
    T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt))

theorem PolygonTriangulation.uses_contact {S : Set Pt} {L : LiftPlane}
    (P : PolygonTriangulation (L.contacts S)) (hL : L.Below S) {p : Pt}
    (hp : p ∈ L.contacts S) : ∃ T ∈ P.triangles, p ∈ T.vertices := by
  obtain ⟨T, hT, ht⟩ := P.cover p (subset_convexHull ℝ _ hp)
  exact ⟨T, hT, (site_mem_convexHull_iff hL (P.vertices_subset T hT) hp.1).mp ht⟩

abbrev PolygonFamily (S : Finset Pt) :=
  ∀ L ∈ polygonPlanes S, PolygonTriangulation (L.contacts S)

variable {S : Finset Pt} {T : Triangle} {L M : LiftPlane}

namespace PolygonFamily

variable (F : PolygonFamily S)

def triangles : Finset Triangle :=
  ((polygonPlanes_finite S.finite_toSet).biUnion' fun L hL =>
    (F L hL).triangles.finite_toSet).toFinset

theorem mem_triangles :
    T ∈ F.triangles ↔ ∃ (L : LiftPlane) (hL : L ∈ polygonPlanes S), T ∈ (F L hL).triangles := by
  rw [triangles, Set.Finite.mem_toFinset]
  exact Set.mem_iUnion₂

theorem mem_iff (hL : L ∈ polygonPlanes S) :
    T ∈ (F L hL).triangles ↔ T ∈ F.triangles ∧ trianglePlane T = L := by
  rw [mem_triangles]
  constructor
  · intro hT
    exact ⟨⟨L, hL, hT⟩, (eq_trianglePlane_of_vertices_subset
      ((F L hL).vertices_subset T hT)).symm⟩
  · rintro ⟨⟨M, hM, hT⟩, he⟩
    have e := (eq_trianglePlane_of_vertices_subset ((F M hM).vertices_subset T hT)).trans he
    subst M
    exact hT

theorem disjoint (hL : L ∈ polygonPlanes S) (hM : M ∈ polygonPlanes S) (hne : L ≠ M) :
    Disjoint (F L hL).triangles (F M hM).triangles := by
  refine Finset.disjoint_left.mpr fun T hT hU => hne ?_
  exact ((F.mem_iff hL).mp hT).2.symm.trans ((F.mem_iff hM).mp hU).2

theorem vertices_subset (T : Triangle) (hT : T ∈ F.triangles) : T.vertices ⊆ S := by
  obtain ⟨L, hL, ht⟩ := (F.mem_triangles).mp hT
  exact Finset.coe_subset.mp (((F L hL).vertices_subset T ht).trans (L.contacts_subset S))

theorem empty_disk (T : Triangle) (hT : T ∈ F.triangles) :
    ∀ p ∈ S, p ∉ T.circumdisk.openDisk := by
  apply (empty_disk_iff_exists_polygonPlane (Finset.coe_subset.mpr (F.vertices_subset T hT))).mpr
  obtain ⟨L, hL, ht⟩ := (F.mem_triangles).mp hT
  exact ⟨L, hL, (F L hL).vertices_subset T ht⟩

theorem common_face (T : Triangle) (hT : T ∈ F.triangles) (U : Triangle) (hU : U ∈ F.triangles) :
    T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt)) := by
  obtain ⟨L, hL, ht⟩ := (F.mem_triangles).mp hT
  obtain ⟨M, hM, hu⟩ := (F.mem_triangles).mp hU
  by_cases he : L = M
  · subst M
    exact (F L hL).common_face T ht U hu
  · exact triangle_common_face_of_distinct_polygons hL hM he
      ((F L hL).vertices_subset T ht) ((F M hM).vertices_subset U hu)

variable (hnc : ¬Collinear ℝ (S : Set Pt))
include hnc

theorem cover (x : Pt) (hx : x ∈ convexHull ℝ (S : Set Pt)) :
    ∃ T ∈ F.triangles, x ∈ T.region := by
  obtain ⟨L, hL, hxL⟩ := exists_polygonPlane S.finite_toSet hnc hx
  obtain ⟨T, hT, ht⟩ := (F L hL).cover x hxL
  exact ⟨T, (F.mem_triangles).mpr ⟨L, hL, hT⟩, ht⟩

theorem uses_sites (p : Pt) (hp : p ∈ S) :
    ∃ T ∈ F.triangles, p ∈ T.vertices := by
  obtain ⟨L, hL, hpL, _⟩ := exists_polygon_vertex S.finite_toSet hnc hp
  obtain ⟨T, hT, ht⟩ := (F L hL).uses_contact hL.1 hpL
  exact ⟨T, (F.mem_triangles).mpr ⟨L, hL, hT⟩, ht⟩

theorem nonempty : F.triangles.Nonempty := by
  have hS : (S : Set Pt) ≠ ∅ := fun he => hnc (he ▸ collinear_empty ℝ Pt)
  obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.mp hS
  obtain ⟨T, hT, _⟩ := F.uses_sites hnc p hp
  exact ⟨T, hT⟩

end PolygonFamily

def assemblePolygons (hnc : ¬Collinear ℝ (S : Set Pt)) (F : PolygonFamily S) :
    DelaunayTriangulation S where
  triangles := F.triangles
  nonempty := F.nonempty hnc
  vertices_subset := F.vertices_subset
  uses_sites := F.uses_sites hnc
  cover := F.cover hnc
  common_face := F.common_face
  empty_disk := F.empty_disk

theorem mem_assemblePolygons_iff (hnc : ¬Collinear ℝ (S : Set Pt)) (F : PolygonFamily S) :
    T ∈ (assemblePolygons hnc F).triangles ↔
      ∃ (L : LiftPlane) (hL : L ∈ polygonPlanes S), T ∈ (F L hL).triangles :=
  F.mem_triangles

@[simp] theorem restrictToPolygon_assemblePolygons (hnc : ¬Collinear ℝ (S : Set Pt))
    (F : PolygonFamily S) (hL : L ∈ polygonPlanes S) :
    (restrictToPolygon (assemblePolygons hnc F) hL).triangles = (F L hL).triangles := by
  ext T
  rw [mem_restrictToPolygon_iff, F.mem_iff hL]
  rfl

def restrictPolygons (D : DelaunayTriangulation S) : PolygonFamily S := fun _ hL =>
  { triangles := (restrictToPolygon D hL).triangles
    vertices_subset := fun _ hT => (mem_polygonTriangles.mp hT).2
    cover := fun _ hx => exists_polygon_triangle D hL hx
    common_face := (restrictToPolygon D hL).common_face }

@[simp] theorem restrictPolygons_assemblePolygons (hnc : ¬Collinear ℝ (S : Set Pt))
    (F : PolygonFamily S) : restrictPolygons (assemblePolygons hnc F) = F := by
  funext L hL
  exact PolygonTriangulation.ext (restrictToPolygon_assemblePolygons hnc F hL)

theorem triangulation_eq_of_triangles_eq {D E : DelaunayTriangulation S}
    (h : D.triangles = E.triangles) : D = E := by
  cases D
  cases E
  cases h
  rfl

@[simp] theorem assemblePolygons_restrictPolygons (hnc : ¬Collinear ℝ (S : Set Pt))
    (D : DelaunayTriangulation S) : assemblePolygons hnc (restrictPolygons D) = D := by
  apply triangulation_eq_of_triangles_eq
  ext T
  rw [mem_assemblePolygons_iff]
  constructor
  · rintro ⟨L, hL, hT⟩
    exact ((mem_restrictToPolygon_iff D hL).mp hT).1
  · intro hT
    have hL := (trianglePlane_mem_polygonPlanes_iff (Finset.coe_subset.mpr
      (D.vertices_subset T hT))).mpr (D.empty_disk T hT)
    exact ⟨_, hL, (mem_restrictToPolygon_iff D hL).mpr ⟨hT, rfl⟩⟩

def polygonFamilyEquiv (hnc : ¬Collinear ℝ (S : Set Pt)) :
    DelaunayTriangulation S ≃ PolygonFamily S where
  toFun := restrictPolygons
  invFun := assemblePolygons hnc
  left_inv := assemblePolygons_restrictPolygons hnc
  right_inv := restrictPolygons_assemblePolygons hnc

theorem nonempty_delaunayTriangulation_iff (hnc : ¬Collinear ℝ (S : Set Pt)) :
    Nonempty (DelaunayTriangulation S) ↔
      ∀ L ∈ polygonPlanes S, Nonempty (PolygonTriangulation (L.contacts S)) := by
  rw [(polygonFamilyEquiv hnc).nonempty_congr]
  exact ⟨fun ⟨F⟩ L hL => ⟨F L hL⟩, fun h => ⟨fun L hL => Classical.choice (h L hL)⟩⟩

end DelaunayDirect.GPMotion
