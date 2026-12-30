import DelaunayDirect.GPMotion.MovedTriangle

noncomputable section

namespace DelaunayDirect.GPMotion

variable {S : Finset Pt} {D : DelaunayTriangulation S} {L : LiftPlane}
  {T U : Triangle} {a c : S} {q : S → Pt}

theorem polygonTriangles_subset (D : DelaunayTriangulation S) (L : LiftPlane) :
    polygonTriangles D L ⊆ D.triangles :=
  fun _ ht => (mem_polygonTriangles.mp ht).1

theorem exists_separating_edge_of_notMem_region (hT : T ∈ D.triangles) {z : Pt}
    (hz : z ∉ T.region) :
    ∃ a c b : S, IncidentTriangle D a c T b.val ∧ (line[ℝ, a.val, c.val]).SOppSide b.val z := by
  obtain ⟨_, _, _, ht⟩ := exists_incidentTriangle_of_mem hT
  rw [ht.mem_region_iff, not_forall] at hz
  obtain ⟨i, hi⟩ := hz
  let B := ht.basis.reindex (Equiv.swap 0 i)
  have hr : Set.range B = (T.vertices : Set Pt) := by
    rw [AffineBasis.coe_reindex, (Equiv.swap 0 i).symm.surjective.range_comp, ht.range_basis]
  let p (j : Fin 3) : S := ⟨B j, D.vertices_subset T hT (hr.subset (Set.mem_range_self j))⟩
  have hb : ![B 0, B 1, B 2] = (B : Fin 3 → Pt) := by
    funext j
    fin_cases j <;> rfl
  have he : IncidentTriangle D (p 1) (p 2) T (p 0).val := by
    refine ⟨hT, (hr.symm.trans (congrArg Set.range hb.symm)).trans ?_⟩
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    rfl
  refine ⟨p 1, p 2, p 0, he, he.sOppSide_of_coord_neg ?_⟩
  have heq : he.basis = B := AffineBasis.ext hb
  rw [heq, AffineBasis.coord_reindex, Equiv.symm_swap, Equiv.swap_apply_left]
  exact lt_of_not_ge hi

theorem IncidentTriangle.not_sOppSide_of_mem_polygonTriangles {b : Pt}
    (ht : IncidentTriangle D a c T b) (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L)
    {x y : Pt} (hx : x ∈ U.vertices) (hy : y ∈ U.vertices) :
    ¬(line[ℝ, a.val, c.val]).SOppSide x y := by
  intro hop
  have hA := (mem_polygonTriangles.mp hT).2
  obtain ⟨hu, hB⟩ := mem_polygonTriangles.mp hU
  obtain ⟨z, hz, hz'⟩ := LiftPlane.crossing_of_sOppSide hL.1 (hA ht.left) (hA ht.right)
    (Subtype.val_injective.ne ht.ne) (hB hx) (hB hy) hop
  have hzu := (convex_convexHull ℝ _).openSegment_subset
    (U.vertex_mem_region hx) (U.vertex_mem_region hy) hz'
  obtain ⟨p, hp⟩ := exists_incidentTriangle ht.ne (ht.incident_of_mem_openSegment hu hz hzu)
  have third {r : Pt} (hr : r ∈ U.vertices) (hoff : r ∉ line[ℝ, a.val, c.val]) : r = p :=
    (Set.mem_insert_iff.mp (hp.vertices.subset hr)).resolve_right
      (fun h => hoff (subset_affineSpan ℝ _ h))
  have he := (third hx hop.left_notMem).trans (third hy hop.right_notMem).symm
  exact (line[ℝ, a.val, c.val]).not_sOppSide_self y (he ▸ hop)

theorem exists_separating_edge_of_ne (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L) (hne : T ≠ U) :
    ∃ a c b d : S, IncidentTriangle D a c T b.val ∧ d.val ∈ U.vertices ∧
      (line[ℝ, a.val, c.val]).SOppSide b.val d.val := by
  have hn : ¬U.vertices ⊆ T.vertices := fun hs => hne (triangle_eq_of_vertices_eq
    (Finset.eq_of_subset_of_card_le hs (by rw [T.card_vertices, U.card_vertices])).symm)
  obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp hn
  have hS := ((mem_polygonTriangles.mp hU).2 hz).1
  obtain ⟨ht, hA⟩ := mem_polygonTriangles.mp hT
  have hout : z ∉ T.region := mt (LiftPlane.site_mem_convexHull_iff hL.1 hA hS).mp hz'
  obtain ⟨a, c, b, he, hop⟩ := exists_separating_edge_of_notMem_region ht hout
  exact ⟨a, c, b, ⟨z, hS⟩, he, hz, hop⟩

theorem exists_linearMap_of_sOppSide {x y u v : Pt} (hxy : x ≠ y)
    (hop : (line[ℝ, x, y]).SOppSide u v) :
    ∃ f : Pt →ₗ[ℝ] ℝ, (∀ z, f z = f x ↔ z ∈ line[ℝ, x, y]) ∧ f x < f u ∧ f v < f x := by
  rw [sOppSide_iff_orientDet hxy] at hop
  simp only [orientDet_eq_sub, sub_neg, sub_pos] at hop
  rcases hop with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · refine ⟨-chordFunctional x y, fun z => ?_, neg_lt_neg hu, neg_lt_neg hv⟩
    rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_inj, chordFunctional_eq_iff hxy]
  · exact ⟨chordFunctional x y, chordFunctional_eq_iff hxy, hu, hv⟩

theorem convexHull_inter_of_separated {A B : Set Pt} {f : Pt →ₗ[ℝ] ℝ} {r : ℝ}
    (hA : ∀ x ∈ A, r ≤ f x) (hB : ∀ x ∈ B, f x ≤ r)
    (hface : ∀ x ∈ B, f x = r → x ∈ A) :
    convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro z ⟨hzA, hzB⟩
  have ge : r ≤ f z := convexHull_min (fun x hx => hA x hx)
    (convex_halfSpace_ge f.isLinear r) hzA
  have bound (y : Pt) (hy : y ∈ convexHull ℝ B) : f y ≤ r :=
    convexHull_min (fun x hx => hB x hx) (convex_halfSpace_le f.isLinear r) hy
  let F := f.toContinuousLinearMap.toExposed (convexHull ℝ B)
  have hf : IsExposed ℝ (convexHull ℝ B) F := ContinuousLinearMap.toExposed.isExposed
  have hz : z ∈ F := ⟨hzB, fun y hy => (bound y hy).trans ge⟩
  have he := convexHull_inter_exposed (Set.Subset.refl B) hf
  refine convexHull_mono ?_ (he.subset ⟨hzB, hz⟩)
  rintro x ⟨hx, _, hmax⟩
  exact ⟨hface x hx ((hB x hx).antisymm (ge.trans (hmax z hzB))), hx⟩

theorem movedVertices_inter (hq : Function.Injective q) (A B : Set Pt) :
    movedVertices q (A ∩ B) = movedVertices q A ∩ movedVertices q B :=
  Set.image_inter (s := {i : S | i.val ∈ A}) (t := {i : S | i.val ∈ B}) hq

theorem movedVertices_pair (q : S → Pt) (i j : S) :
    movedVertices q {i.val, j.val} = {q i, q j} := by
  simpa only [Set.pair_eq_singleton] using movedVertices_triple q i j j

theorem movedVertices_singleton (q : S → Pt) (i : S) :
    movedVertices q {i.val} = {q i} := by
  simpa only [Set.pair_eq_singleton] using movedVertices_pair q i i

namespace PreservesOrientations

variable (h : PreservesOrientations (Subtype.val : S → Pt) q)
include h

theorem movedTriangle_common_face (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L) :
    let X := h.movedTriangle (polygonTriangles_subset D L hT)
    let Y := h.movedTriangle (polygonTriangles_subset D L hU)
    X.region ∩ Y.region = convexHull ℝ ((X.vertices : Set Pt) ∩ Y.vertices) := by
  dsimp only
  rw [Triangle.region, Triangle.region]
  rcases eq_or_ne T U with rfl | hne
  · rw [Set.inter_self, Set.inter_self]
  obtain ⟨a, c, b, d, ht, hd, hop⟩ := exists_separating_edge_of_ne hL hT hU hne
  have hA := (mem_polygonTriangles.mp hT).2
  have hB := (mem_polygonTriangles.mp hU).2
  have hac := (h.injective_of_polygon hL).ne ht.ne
  have hbd := (h.sOppSide_iff hL (hA ht.left) (hA ht.right) ht.ne
    (hA ht.third) (hB hd)).mpr hop
  obtain ⟨f, hf, hb, hd'⟩ := exists_linearMap_of_sOppSide hac hbd
  rw [ht.vertices_movedTriangle h, h.vertices_movedTriangle (polygonTriangles_subset D L hU)]
  refine convexHull_inter_of_separated (f := f) (r := f (q a)) ?_ ?_ ?_
  · rintro _ (rfl | rfl | rfl)
    · exact hb.le
    · exact le_rfl
    · exact ((hf _).mpr (right_mem_affineSpan_pair ℝ _ _)).ge
  · rintro _ ⟨i, hi, rfl⟩
    by_contra! hlt
    apply ht.not_sOppSide_of_mem_polygonTriangles hL hT hU hd hi
    exact (h.sOppSide_iff hL (hA ht.left) (hA ht.right) ht.ne (hB hd) (hB hi)).mp
      (sOppSide_of_lt_of_lt hf hd' hlt)
  · intro z hz he
    have hline := h.movedVertices_inter_line D hL (mem_movedVertices q (hA ht.left))
      (mem_movedVertices q (hA ht.right)) hac
    exact Set.mem_insert_of_mem _ (hline.subset ⟨movedVertices_mono q hB hz, (hf z).mp he⟩)

theorem movedTriangle_inter (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L) :
    (h.movedTriangle (polygonTriangles_subset D L hT)).region ∩
      (h.movedTriangle (polygonTriangles_subset D L hU)).region =
      convexHull ℝ (movedVertices q ((T.vertices : Set Pt) ∩ U.vertices)) := by
  rw [h.movedTriangle_common_face hL hT hU, h.vertices_movedTriangle,
    h.vertices_movedTriangle, movedVertices_inter (h.injective_of_polygon hL)]

theorem movedTriangle_inter_eq_iff (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L)
    {A : Set Pt} (hA : A ⊆ L.contacts S) :
    (h.movedTriangle (polygonTriangles_subset D L hT)).region ∩
      (h.movedTriangle (polygonTriangles_subset D L hU)).region =
      convexHull ℝ (movedVertices q A) ↔ (T.vertices : Set Pt) ∩ U.vertices = A := by
  rw [h.movedTriangle_inter hL hT hU]
  have hI : (T.vertices : Set Pt) ∩ U.vertices ⊆ L.contacts S :=
    Set.inter_subset_left.trans (mem_polygonTriangles.mp hT).2
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  rw [← movedVertices_eq_iff (h.injective_of_polygon hL) (hI.trans (L.contacts_subset S))
    (hA.trans (L.contacts_subset S)),
    ← h.extremePoints_convexHull_of_subset D hL (movedVertices_mono q hI), he,
    h.extremePoints_convexHull_of_subset D hL (movedVertices_mono q hA)]

theorem disjoint_movedTriangle_iff (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L) :
    Disjoint (h.movedTriangle (polygonTriangles_subset D L hT)).region
      (h.movedTriangle (polygonTriangles_subset D L hU)).region ↔
      Disjoint (T.vertices : Set Pt) (U.vertices : Set Pt) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty]
  simpa [movedVertices] using h.movedTriangle_inter_eq_iff hL hT hU (Set.empty_subset _)

theorem movedTriangle_inter_singleton_iff (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L)
    (ha : a.val ∈ L.contacts S) :
    (h.movedTriangle (polygonTriangles_subset D L hT)).region ∩
      (h.movedTriangle (polygonTriangles_subset D L hU)).region = {q a} ↔
      (T.vertices : Set Pt) ∩ U.vertices = {a.val} := by
  simpa only [movedVertices_singleton, convexHull_singleton] using
    h.movedTriangle_inter_eq_iff hL hT hU (Set.singleton_subset_iff.mpr ha)

theorem movedTriangle_inter_segment_iff (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L)
    (ha : a.val ∈ L.contacts S) (hc : c.val ∈ L.contacts S) :
    (h.movedTriangle (polygonTriangles_subset D L hT)).region ∩
      (h.movedTriangle (polygonTriangles_subset D L hU)).region = segment ℝ (q a) (q c) ↔
      (T.vertices : Set Pt) ∩ U.vertices = {a.val, c.val} := by
  simpa only [movedVertices_pair, convexHull_pair] using
    h.movedTriangle_inter_eq_iff hL hT hU (Set.pair_subset ha hc)

theorem exists_flipQuadrilateral_of_mem_moved_inter (hL : L ∈ polygonPlanes S)
    (hT : T ∈ polygonTriangles D L) (hU : U ∈ polygonTriangles D L) (hne : T ≠ U)
    {z : Pt} (hz : z ∈ (h.movedTriangle (polygonTriangles_subset D L hT)).region ∩
      (h.movedTriangle (polygonTriangles_subset D L hU)).region)
    (hoff : z ∉ movedVertices q (L.contacts S)) :
    ∃ a b c d : S, FlipQuadrilateral D a b c d T U ∧ z ∈ openSegment ℝ (q a) (q c) := by
  obtain ⟨ht, hA⟩ := mem_polygonTriangles.mp hT
  obtain ⟨hu, hB⟩ := mem_polygonTriangles.mp hU
  rcases ((T.vertices : Set Pt) ∩ U.vertices).subsingleton_or_nontrivial with
    hs | ⟨x, hx, y, hy, hxy⟩
  · rcases hs.eq_empty_or_singleton with he | ⟨x, he⟩
    · have hd := (h.disjoint_movedTriangle_iff hL hT hU).mpr
        (Set.disjoint_iff_inter_eq_empty.mpr he)
      exact (Set.disjoint_left.mp hd hz.1 hz.2).elim
    · have hx := hA (he.symm.subset (Set.mem_singleton x)).1
      let i : S := ⟨x, hx.1⟩
      have heq : z = q i := ((h.movedTriangle_inter_singleton_iff hL hT hU
        (a := i) hx).mpr he).subset hz
      exact (hoff (heq.symm ▸ mem_movedVertices q (i := i) hx)).elim
  · let i : S := ⟨x, (hA hx.1).1⟩
    let j : S := ⟨y, (hA hy.1).1⟩
    have hij : i ≠ j := ne_of_apply_ne Subtype.val hxy
    obtain ⟨_, t⟩ := exists_incidentTriangle hij (mem_incidentTriangles.mpr ⟨ht, hx.1, hy.1⟩)
    obtain ⟨_, u⟩ := exists_incidentTriangle hij (mem_incidentTriangles.mpr ⟨hu, hx.2, hy.2⟩)
    have hp := (LiftPlane.eq_trianglePlane_of_vertices_subset hA).symm.trans
      (LiftPlane.eq_trianglePlane_of_vertices_subset hB)
    have F : FlipQuadrilateral D i t.thirdSite j u.thirdSite T U :=
      ⟨t, u, hne, circumdisk_eq_of_trianglePlane_eq hp, LiftPlane.crossing_of_sOppSide hL.1
        (hA hx.1) (hA hy.1) hxy (hA t.third) (hB u.third) (t.sOppSide_of_ne u hne)⟩
    refine ⟨_, _, _, _, F, mem_openSegment_of_ne_left_right ?_ ?_ ((F.moved_inter h).subset hz)⟩
    · exact fun e => hoff (e ▸ mem_movedVertices q (i := i) (hA hx.1))
    · exact fun e => hoff (e ▸ mem_movedVertices q (i := j) (hA hy.1))

theorem vertices_subset_moved_polygonTriangles (D : DelaunayTriangulation S) (L : LiftPlane)
    (X : Triangle) (hX : X ∈ h.movedTriangles (polygonTriangles_subset D L)) :
    (X.vertices : Set Pt) ⊆ movedVertices q (L.contacts S) := by
  obtain ⟨T, hT, rfl⟩ := (h.mem_movedTriangles _).mp hX
  rw [h.vertices_movedTriangle]
  exact movedVertices_mono q (mem_polygonTriangles.mp hT).2

theorem common_face_moved_polygonTriangles (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S)
    (X : Triangle) (hX : X ∈ h.movedTriangles (polygonTriangles_subset D L))
    (Y : Triangle) (hY : Y ∈ h.movedTriangles (polygonTriangles_subset D L)) :
    X.region ∩ Y.region = convexHull ℝ ((X.vertices : Set Pt) ∩ Y.vertices) := by
  obtain ⟨T, hT, rfl⟩ := (h.mem_movedTriangles _).mp hX
  obtain ⟨U, hU, rfl⟩ := (h.mem_movedTriangles _).mp hY
  exact h.movedTriangle_common_face hL hT hU

end PreservesOrientations

end DelaunayDirect.GPMotion
