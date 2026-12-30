import DelaunayDirect.GPMotion.MovedPolygon
import DelaunayDirect.GPMotion.FlipQuadrilateral

noncomputable section

namespace DelaunayDirect.GPMotion

variable {S : Finset Pt} {D : DelaunayTriangulation S} {q : S → Pt}
  {a b c d i : S} {T U V : Triangle} {L : LiftPlane}

theorem movedVertices_val {A : Set Pt} (hA : A ⊆ S) :
    movedVertices (Subtype.val : S → Pt) A = A :=
  Set.image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hA)

theorem movedVertices_eq_iff {A B : Set Pt} (hq : Function.Injective q)
    (hA : A ⊆ S) (hB : B ⊆ S) :
    movedVertices q A = movedVertices q B ↔ A = B := by
  refine ⟨fun he => ?_, congrArg (movedVertices q)⟩
  rw [← movedVertices_val hA, ← movedVertices_val hB]
  exact congrArg (Set.image (Subtype.val : S → Pt)) (hq.image_injective he)

theorem movedVertices_triple (q : S → Pt) (a b c : S) :
    movedVertices q {a.val, b.val, c.val} = {q a, q b, q c} := by
  have he : {i : S | i.val ∈ ({a.val, b.val, c.val} : Set Pt)} = {a, b, c} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  rw [movedVertices, he, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]

namespace PreservesOrientations

variable (h : PreservesOrientations (Subtype.val : S → Pt) q)
include h

theorem injective_of_triangulation (D : DelaunayTriangulation S) : Function.Injective q := by
  obtain ⟨T, hT⟩ := D.nonempty
  obtain ⟨L, ⟨hL, _⟩, _⟩ := triangle_refines_polygon D hT
  exact h.injective_of_polygon hL

theorem existsUnique_movedTriangle (hT : T ∈ D.triangles) :
    ∃! V : Triangle, (V.vertices : Set Pt) = movedVertices q T.vertices := by
  classical
  obtain ⟨a, c, b, ht⟩ := exists_incidentTriangle_of_mem hT
  have hn := h.not_collinear (i := b) (j := a) (k := c) ht.noncollinear
  obtain ⟨O, hb, ha, hc⟩ := exists_disk_of_not_collinear hn
  let V : Triangle := ⟨{q b, q a, q c}, Finset.card_eq_three.mpr ⟨_, _, _,
    ne₁₂_of_not_collinear hn, ne₁₃_of_not_collinear hn, ne₂₃_of_not_collinear hn, rfl⟩,
    O, by
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      exact Set.insert_subset hb (Set.pair_subset ha hc)⟩
  have hv : (V.vertices : Set Pt) = movedVertices q T.vertices := by
    rw [ht.vertices, movedVertices_triple]
    simp [V]
  exact ⟨V, hv, fun W hw => triangle_eq_of_vertices_eq (Finset.coe_injective (hw.trans hv.symm))⟩

def movedTriangle (hT : T ∈ D.triangles) : Triangle :=
  (h.existsUnique_movedTriangle hT).exists.choose

theorem vertices_movedTriangle (hT : T ∈ D.triangles) :
    ((h.movedTriangle hT).vertices : Set Pt) = movedVertices q T.vertices :=
  (h.existsUnique_movedTriangle hT).exists.choose_spec

theorem region_movedTriangle (hT : T ∈ D.triangles) :
    (h.movedTriangle hT).region = convexHull ℝ (movedVertices q T.vertices) := by
  rw [Triangle.region, h.vertices_movedTriangle hT]

theorem vertices_movedTriangle_subset (hT : T ∈ D.triangles) :
    (h.movedTriangle hT).vertices ⊆ siteImage q := by
  rw [← Finset.coe_subset, h.vertices_movedTriangle hT, coe_siteImage]
  exact Set.image_subset_range _ _

theorem mem_movedTriangle_iff (hT : T ∈ D.triangles) :
    q i ∈ (h.movedTriangle hT).vertices ↔ i.val ∈ T.vertices := by
  rw [← Finset.mem_coe, h.vertices_movedTriangle hT]
  exact mem_movedVertices_iff (h.injective_of_triangulation D)

theorem mem_region_movedTriangle_iff (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hi : i.val ∈ L.contacts S) :
    q i ∈ (h.movedTriangle (mem_polygonTriangles.mp hT).1).region ↔ i.val ∈ T.vertices := by
  rw [h.region_movedTriangle]
  exact h.mem_convexHull_movedVertices_iff D hL (mem_polygonTriangles.mp hT).2 hi

theorem movedTriangle_eq_iff (hT : T ∈ D.triangles) (hU : U ∈ D.triangles) :
    h.movedTriangle hT = h.movedTriangle hU ↔ T = U := by
  refine ⟨fun he => triangle_eq_of_vertices_eq (Finset.coe_injective ?_), by rintro rfl; rfl⟩
  rw [← movedVertices_eq_iff (h.injective_of_triangulation D)
    (D.vertices_subset T hT) (D.vertices_subset U hU),
    ← h.vertices_movedTriangle hT, ← h.vertices_movedTriangle hU, he]

theorem movedTriangle_injective (D : DelaunayTriangulation S) :
    Function.Injective (fun T : D.triangles => h.movedTriangle T.property) :=
  fun _ _ he => Subtype.ext ((h.movedTriangle_eq_iff _ _).mp he)

variable {A : Finset Triangle}

def movedTriangles (hA : A ⊆ D.triangles) : Finset Triangle :=
  A.attach.map ⟨fun T => h.movedTriangle (hA T.property),
    fun _ _ he => Subtype.ext ((h.movedTriangle_eq_iff _ _).mp he)⟩

theorem mem_movedTriangles (hA : A ⊆ D.triangles) :
    V ∈ h.movedTriangles hA ↔ ∃ (T : Triangle) (hT : T ∈ A), h.movedTriangle (hA hT) = V := by
  simp only [movedTriangles, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  rfl

theorem movedTriangle_mem_movedTriangles_iff (hA : A ⊆ D.triangles) (hT : T ∈ D.triangles) :
    h.movedTriangle hT ∈ h.movedTriangles hA ↔ T ∈ A := by
  rw [h.mem_movedTriangles]
  exact ⟨fun ⟨U, hU, he⟩ => ((h.movedTriangle_eq_iff _ _).mp he) ▸ hU,
    fun ht => ⟨T, ht, rfl⟩⟩

theorem card_movedTriangles (hA : A ⊆ D.triangles) :
    (h.movedTriangles hA).card = A.card := by
  rw [movedTriangles, Finset.card_map, Finset.card_attach]

end PreservesOrientations

theorem PreservesOrientations.movedTriangle_val
    (h : PreservesOrientations (Subtype.val : S → Pt) Subtype.val)
    (hT : T ∈ D.triangles) : h.movedTriangle hT = T := by
  apply triangle_eq_of_vertices_eq
  apply Finset.coe_injective
  rw [h.vertices_movedTriangle, movedVertices_val (D.vertices_subset T hT)]

theorem IncidentTriangle.vertices_movedTriangle (ht : IncidentTriangle D a c T b.val)
    (h : PreservesOrientations Subtype.val q) :
    ((h.movedTriangle ht.mem).vertices : Set Pt) = {q b, q a, q c} := by
  rw [h.vertices_movedTriangle, ht.vertices, movedVertices_triple]

theorem IncidentTriangle.region_movedTriangle (ht : IncidentTriangle D a c T b.val)
    (h : PreservesOrientations Subtype.val q) :
    (h.movedTriangle ht.mem).region = convexHull ℝ {q b, q a, q c} := by
  rw [Triangle.region, ht.vertices_movedTriangle h]

theorem incidentTriangles_subset (D : DelaunayTriangulation S) (a c : S) :
    incidentTriangles D a c ⊆ D.triangles :=
  fun _ ht => (mem_incidentTriangles.mp ht).1

namespace FlipQuadrilateral

variable (F : FlipQuadrilateral D a b c d T U)
include F

theorem diagonal_contacts :
    (trianglePlane T).IsDiagonal S a c ∧ b.val ∈ (trianglePlane T).contacts S ∧
      d.val ∈ (trianglePlane T).contacts S := by
  have hd := isDiagonal_of_incident_triangle D F.optional F.first.mem F.first.left F.first.right
  refine ⟨hd, (triangle_support D F.first.mem).2 F.first.third, ?_⟩
  rw [← hd.trianglePlane_eq D F.second.mem F.second.left F.second.right]
  exact (triangle_support D F.second.mem).2 F.second.third

theorem disjoint_diagonals : Disjoint ({a, c} : Set S) {b, d} := by
  rw [disjoint_comm, Set.disjoint_insert_left, Set.disjoint_singleton_left]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨⟨F.first.rotate.ne, F.first.symm.rotate.ne⟩,
    F.second.rotate.ne, F.second.symm.rotate.ne⟩

theorem oppositeSites_eq_pair : (oppositeSites D a c : Set S) = {b, d} := by
  have hsub : ({b, d} : Set S) ⊆ oppositeSites D a c :=
    Set.pair_subset F.first.thirdSite_mem F.second.thirdSite_mem
  refine (Set.eq_of_subset_of_ncard_le hsub ?_).symm
  rw [Set.ncard_pair F.bd_ne, Set.ncard_coe_finset,
    card_oppositeSites_eq_card_incidentTriangles D F.first.ne, ← Set.ncard_coe_finset,
    F.first.incidentTriangles_eq_pair F.second F.ne, Set.ncard_pair F.ne]

variable (h : PreservesOrientations (Subtype.val : S → Pt) q)
include h

theorem moved_sOppSide : (line[ℝ, q a, q c]).SOppSide (q b) (q d) := by
  obtain ⟨hd, hb, hd'⟩ := F.diagonal_contacts
  exact (h.sOppSide_iff hd.polygon hd.left hd.right F.first.ne hb hd').mpr
    (F.first.sOppSide_of_ne F.second F.ne)

theorem moved_crossing :
    (openSegment ℝ (q a) (q c) ∩ openSegment ℝ (q b) (q d)).Nonempty := by
  obtain ⟨hd, hb, hd'⟩ := F.diagonal_contacts
  exact (h.crossing_iff D hd.polygon hd.left hd.right F.first.ne hb hd'
    F.disjoint_diagonals).mpr F.crossing

theorem moved_vertices_inter :
    ((h.movedTriangle F.first.mem).vertices : Set Pt) ∩ (h.movedTriangle F.second.mem).vertices =
      {q a, q c} := by
  rw [F.first.vertices_movedTriangle h, F.second.vertices_movedTriangle h,
    Set.insert_inter_of_notMem, Set.inter_eq_left.mpr (Set.subset_insert _ _)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, (h.injective_of_triangulation D).eq_iff,
    not_or]
  exact ⟨F.bd_ne, F.first.rotate.ne, F.first.symm.rotate.ne⟩

theorem moved_inter :
    (h.movedTriangle F.first.mem).region ∩ (h.movedTriangle F.second.mem).region =
      segment ℝ (q a) (q c) := by
  rw [F.first.region_movedTriangle h, F.second.region_movedTriangle h]
  exact convexHull_triples_inter_of_sOppSide (F.moved_sOppSide h)

theorem moved_common_face :
    (h.movedTriangle F.first.mem).region ∩ (h.movedTriangle F.second.mem).region =
      convexHull ℝ (((h.movedTriangle F.first.mem).vertices : Set Pt) ∩
        (h.movedTriangle F.second.mem).vertices) := by
  rw [F.moved_inter h, F.moved_vertices_inter h, convexHull_pair]

theorem moved_vertices_union :
    ((h.movedTriangle F.first.mem).vertices : Set Pt) ∪ (h.movedTriangle F.second.mem).vertices =
      {q a, q b, q c, q d} := by
  rw [F.first.vertices_movedTriangle h, F.second.vertices_movedTriangle h, Set.insert_union,
    Set.union_insert, Set.union_self, Set.insert_comm (q d) (q a), Set.pair_comm (q d) (q c),
    Set.insert_comm (q b) (q a)]

theorem moved_union :
    (h.movedTriangle F.first.mem).region ∪ (h.movedTriangle F.second.mem).region =
      convexHull ℝ {q a, q b, q c, q d} := by
  rw [F.first.region_movedTriangle h, F.second.region_movedTriangle h,
    ← convexHull_four_eq_union_of_crossing (F.moved_crossing h), Set.insert_union,
    Set.singleton_union, Set.insert_comm (q c) (q b)]

def movedPair : PolygonTriangulation {q a, q b, q c, q d} := by
  refine (PolygonTriangulation.single (h.movedTriangle F.first.mem)).glue
    (PolygonTriangulation.single (h.movedTriangle F.second.mem))
    (Set.subset_union_left.trans (F.moved_vertices_union h).subset)
    (Set.subset_union_right.trans (F.moved_vertices_union h).subset) (F.moved_union h).symm ?_
  simpa only [PolygonTriangulation.single, Finset.mem_singleton, forall_eq] using
    F.moved_common_face h

theorem mem_movedPair :
    V ∈ (F.movedPair h).triangles ↔
      V = h.movedTriangle F.first.mem ∨ V = h.movedTriangle F.second.mem := by
  simp [movedPair, PolygonTriangulation.glue, PolygonTriangulation.single]

theorem triangles_movedPair :
    (F.movedPair h).triangles = h.movedTriangles (incidentTriangles_subset D a c) := by
  ext V
  rw [F.mem_movedPair h, h.mem_movedTriangles]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨T, F.first.incident, rfl⟩
    · exact ⟨U, F.second.incident, rfl⟩
  · rintro ⟨W, hw, rfl⟩
    rw [h.movedTriangle_eq_iff, h.movedTriangle_eq_iff]
    exact (F.first.incidentTriangles_eq_pair F.second F.ne).subset hw

end FlipQuadrilateral

theorem PreservesOrientations.exists_movedPair_of_optionalGraph_adj
    (h : PreservesOrientations Subtype.val q) (D : DelaunayTriangulation S)
    (hac : (optionalGraph D).Adj a c) :
    ∃ b d : S, (oppositeSites D a c : Set S) = {b, d} ∧
      ∃ P : PolygonTriangulation {q a, q b, q c, q d},
      P.triangles = h.movedTriangles (incidentTriangles_subset D a c) ∧
      (⋂ V ∈ P.triangles, V.region) = segment ℝ (q a) (q c) := by
  obtain ⟨b, d, T, U, F⟩ := exists_flipQuadrilateral_of_optionalGraph_adj D hac
  refine ⟨b, d, F.oppositeSites_eq_pair, F.movedPair h, F.triangles_movedPair h, ?_⟩
  simpa only [FlipQuadrilateral.movedPair, PolygonTriangulation.glue, PolygonTriangulation.single,
    Finset.set_biInter_inter, Finset.set_biInter_singleton] using F.moved_inter h

end DelaunayDirect.GPMotion
