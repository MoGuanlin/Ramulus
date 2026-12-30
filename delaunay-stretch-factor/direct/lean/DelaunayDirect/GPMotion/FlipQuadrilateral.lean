module

public import DelaunayDirect.GPMotion.DiagonalRating
import Mathlib.Analysis.Convex.Join

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

section Quadrilateral

variable {a b c d : Pt}

theorem convexHull_four_eq_union_of_crossing
    (hx : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty) :
    convexHull ℝ ({a, c} ∪ {b, d} : Set Pt) =
      convexHull ℝ {b, a, c} ∪ convexHull ℝ {d, a, c} := by
  obtain ⟨x, hx, hx'⟩ := hx
  let H (p : Pt) := convexHull ℝ ({p, a, c} : Set Pt)
  have base (p : Pt) : segment ℝ a c ⊆ H p := by
    rw [← convexHull_pair]
    exact convexHull_mono (Set.subset_insert _ _)
  have tip (p : Pt) : p ∈ H p := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have cross (p : Pt) : x ∈ H p := base p (openSegment_subset_segment _ _ _ hx)
  have split : segment ℝ b d ⊆ H b ∪ H d := by
    have hl := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hx')).mem_affineSpan
    refine (openSegment_subset_iff_segment_subset (Or.inl (tip b)) (Or.inr (tip d))).mp ?_
    refine (openSegment_subset_union b d hl).trans (Set.insert_subset (Or.inl (cross b)) ?_)
    exact Set.union_subset_union
      ((convex_convexHull ℝ _).openSegment_subset (tip b) (cross b))
      ((convex_convexHull ℝ _).openSegment_subset (cross d) (tip d))
  have sub (p : Pt) (hp : p ∈ ({b, d} : Set Pt)) :
      H p ⊆ convexHull ℝ ({a, c} ∪ {b, d} : Set Pt) :=
    convexHull_mono (Set.insert_subset (Or.inr hp) Set.subset_union_left)
  refine Set.Subset.antisymm ?_ (Set.union_subset (sub b (by simp)) (sub d (by simp)))
  rw [convexHull_union (Set.insert_nonempty _ _) (Set.insert_nonempty _ _),
    convexHull_pair, convexHull_pair]
  intro z hz
  obtain ⟨p, hp, q, hq, hz⟩ := mem_convexJoin.mp hz
  rcases split hq with h | h
  · exact Or.inl ((convex_convexHull ℝ _).segment_subset (base b hp) h hz)
  · exact Or.inr ((convex_convexHull ℝ _).segment_subset (base d hp) h hz)

theorem convexHull_triples_inter_of_sOppSide (hop : (line[ℝ, b, d]).SOppSide a c) :
    convexHull ℝ {a, b, d} ∩ convexHull ℝ {c, b, d} = segment ℝ b d := by
  have base (p : Pt) : segment ℝ b d ⊆ convexHull ℝ {p, b, d} := by
    rw [← convexHull_pair]
    exact convexHull_mono (Set.subset_insert _ _)
  refine Set.Subset.antisymm ?_ (Set.subset_inter (base a) (base c))
  rw [← convexJoin_singleton_segment, ← convexJoin_singleton_segment]
  rintro x ⟨ha, hc⟩
  obtain ⟨_, rfl, y, hy, hxy⟩ := mem_convexJoin.mp ha
  obtain ⟨_, rfl, z, hz, hxz⟩ := mem_convexJoin.mp hc
  have hy' := (mem_segment_iff_wbtw.mp hy).mem_affineSpan
  have hz' := (mem_segment_iff_wbtw.mp hz).mem_affineSpan
  have hw := mem_segment_iff_wbtw.mp hxy
  have hx : x ∈ line[ℝ, b, d] := by
    by_contra hn
    exact hop.not_wSameSide ((hw.wSameSide₁₂ hy').trans
      ((mem_segment_iff_wbtw.mp hxz).wSameSide₂₁ hz') hn)
  have he : y = x := by
    by_contra hn
    exact hop.left_notMem (affineSpan_pair_le_of_mem_of_mem hy' hx
      (hw.left_mem_affineSpan_of_right_ne hn))
  exact he ▸ hy

end Quadrilateral

variable {S : Finset Pt} {D : DelaunayTriangulation S} {a b c d : S}
    {T U : Triangle}

theorem IncidentTriangle.incident_of_mem_openSegment {p z : Pt}
    (h : IncidentTriangle D a c T p) (hU : U ∈ D.triangles)
    (hz : z ∈ openSegment ℝ a.val c.val) (hu : z ∈ U.region) :
    U ∈ incidentTriangles D a c := by
  have ht := (convex_convexHull ℝ _).openSegment_subset
    (T.vertex_mem_region h.left) (T.vertex_mem_region h.right) hz
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht', rfl⟩ := hz
  refine mem_incidentTriangles.mpr ⟨hU, h.vertex_mem_of_coord_ne_zero hU ht hu (i := 1) ?_,
    h.vertex_mem_of_coord_ne_zero hU ht hu (i := 2) ?_⟩
  · change h.basis.coord 1 (AffineMap.lineMap (h.basis 1) (h.basis 2) t) ≠ 0
    rw [AffineMap.apply_lineMap, h.basis.coord_apply_eq, h.basis.coord_apply_ne (by decide),
      AffineMap.lineMap_apply_ring, mul_one, mul_zero, add_zero]
    exact (sub_pos.mpr ht'.2).ne'
  · change h.basis.coord 2 (AffineMap.lineMap (h.basis 1) (h.basis 2) t) ≠ 0
    rw [AffineMap.apply_lineMap, h.basis.coord_apply_ne (by decide), h.basis.coord_apply_eq,
      AffineMap.lineMap_apply_ring, mul_zero, mul_one, zero_add]
    exact ht'.1.ne'

structure FlipQuadrilateral (D : DelaunayTriangulation S) (a b c d : S) (T U : Triangle) : Prop where
  first : IncidentTriangle D a c T b.val
  second : IncidentTriangle D a c U d.val
  ne : T ≠ U
  disk_eq : T.circumdisk = U.circumdisk
  crossing : (openSegment ℝ a.val c.val ∩ openSegment ℝ b.val d.val).Nonempty

theorem exists_flipQuadrilateral_of_optionalGraph_adj (D : DelaunayTriangulation S)
    (h : (optionalGraph D).Adj a c) : ∃ b d T U, FlipQuadrilateral D a b c d T U := by
  obtain ⟨T, U, _, _, ht, hu, hne, hx, he, _⟩ := exists_cyclic_pair_of_optionalGraph_adj D h
  exact ⟨ht.thirdSite, hu.thirdSite, T, U, ht, hu, hne, he, hx⟩

theorem exists_lower_rated_flipQuadrilateral {f : S → ℝ} (hf : ForcedFeasible Subtype.val f)
    (h : ¬StrictOptional D f) :
    ∃ a b c d T U, MaxRatedDiagonal D f a c ∧ FlipQuadrilateral D a b c d T U ∧
      pairRating f b d < pairRating f a c := by
  obtain ⟨a, c, hm, T, U, b, d, ht, hu, hne, he, _, hx, hlt⟩ := exists_lower_rated_crossing hf h
  exact ⟨a, b, c, d, T, U, hm, ⟨ht, hu, hne, he, hx⟩, hlt⟩

namespace FlipQuadrilateral

variable (q : FlipQuadrilateral D a b c d T U)
include q

theorem reverse : FlipQuadrilateral D c b a d T U :=
  ⟨q.first.symm, q.second.symm, q.ne, q.disk_eq, by rw [openSegment_symm ℝ c.val]; exact q.crossing⟩

theorem optional : (optionalGraph D).Adj a c := by
  apply (q.first.optionalGraph_adj_iff_trianglePlane_eq q.second q.ne).mpr
  rw [trianglePlane, trianglePlane, q.disk_eq]

theorem bd_ne : b ≠ d := q.first.thirdSite_ne_of_ne q.second q.ne

theorem not_adj : ¬D.graph.Adj b d := by
  intro h
  obtain ⟨V, _, hv⟩ := exists_incidentTriangle_of_adj D h
  obtain ⟨x, hac, hbd⟩ := q.crossing
  have ht := (convex_convexHull ℝ _).openSegment_subset (T.vertex_mem_region q.first.left)
    (T.vertex_mem_region q.first.right) hac
  have hd := (mem_incidentTriangles.mp (hv.incident_of_mem_openSegment q.first.mem hbd ht)).2.2
  have hm := q.first.vertices.subset hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  exact hm.elim (Subtype.val_injective.ne q.bd_ne.symm) fun h' =>
    h'.elim (ne₁₂_of_not_collinear q.second.noncollinear)
      (ne₁₃_of_not_collinear q.second.noncollinear)

theorem not_forced : ¬(forcedGraph (Subtype.val : S → Pt)).Adj b d :=
  fun h => q.not_adj (forcedGraph_le D h)

def triangleA : Triangle := by
  classical
  refine ⟨{a.val, b.val, d.val}, Finset.card_eq_three.mpr ⟨_, _, _,
    (ne₁₂_of_not_collinear q.first.noncollinear).symm,
    (ne₁₂_of_not_collinear q.second.noncollinear).symm,
    Subtype.val_injective.ne q.bd_ne, rfl⟩, T.circumdisk, ?_⟩
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
  exact Set.insert_subset (T.on_circle q.first.left) (Set.pair_subset (T.on_circle q.first.third)
    (q.disk_eq.symm ▸ U.on_circle q.second.third))

def triangleC : Triangle := q.reverse.triangleA

theorem vertices_triangleA : (q.triangleA.vertices : Set Pt) = {a.val, b.val, d.val} := by
  simp [triangleA]

theorem vertices_triangleC : (q.triangleC.vertices : Set Pt) = {c.val, b.val, d.val} :=
  q.reverse.vertices_triangleA

theorem new_vertices_inter :
    (q.triangleA.vertices : Set Pt) ∩ q.triangleC.vertices = {b.val, d.val} := by
  rw [q.vertices_triangleA, q.vertices_triangleC, Set.insert_inter_of_notMem,
    Set.inter_eq_left.mpr (Set.subset_insert _ _)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨Subtype.val_injective.ne q.first.ne, (ne₁₂_of_not_collinear q.first.noncollinear).symm,
    (ne₁₂_of_not_collinear q.second.noncollinear).symm⟩

theorem new_ne : q.triangleA ≠ q.triangleC := by
  intro he
  have h := q.new_vertices_inter
  rw [he, Set.inter_self] at h
  have hc := congrArg Set.ncard h
  rw [Set.ncard_coe_finset, Triangle.card_vertices, Set.ncard_pair (Subtype.val_injective.ne q.bd_ne)]
    at hc
  exact (by decide : 3 ≠ 2) hc

theorem sOppSide_bd : (line[ℝ, b.val, d.val]).SOppSide a.val c.val := by
  obtain ⟨x, hac, hbd⟩ := q.crossing
  have hw := mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hac)
  have hl := (mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hbd)).mem_affineSpan
  refine ⟨hw.wOppSide₁₃ hl, fun ha => q.triangleA.noncollinear ?_,
    fun hc => q.triangleC.noncollinear ?_⟩
  · rw [q.vertices_triangleA]
    exact collinear_insert_of_mem_affineSpan_pair ha
  · rw [q.vertices_triangleC]
    exact collinear_insert_of_mem_affineSpan_pair hc

theorem old_inter : T.region ∩ U.region = segment ℝ a.val c.val := by
  rw [Triangle.region, Triangle.region, q.first.vertices, q.second.vertices]
  exact convexHull_triples_inter_of_sOppSide (q.first.sOppSide_of_ne q.second q.ne)

theorem new_inter : q.triangleA.region ∩ q.triangleC.region = segment ℝ b.val d.val := by
  rw [Triangle.region, Triangle.region, q.vertices_triangleA, q.vertices_triangleC]
  exact convexHull_triples_inter_of_sOppSide q.sOppSide_bd

theorem new_common_face : q.triangleA.region ∩ q.triangleC.region =
    convexHull ℝ ((q.triangleA.vertices : Set Pt) ∩ q.triangleC.vertices) := by
  rw [q.new_inter, q.new_vertices_inter, convexHull_pair]

theorem old_union : T.region ∪ U.region = convexHull ℝ {a.val, b.val, c.val, d.val} := by
  rw [Triangle.region, Triangle.region, q.first.vertices, q.second.vertices,
    ← convexHull_four_eq_union_of_crossing q.crossing, Set.insert_union, Set.singleton_union,
    Set.insert_comm c.val b.val]

theorem new_union : q.triangleA.region ∪ q.triangleC.region =
    convexHull ℝ {a.val, b.val, c.val, d.val} := by
  have hx := q.crossing
  rw [Set.inter_comm] at hx
  rw [Triangle.region, Triangle.region, q.vertices_triangleA, q.vertices_triangleC,
    ← convexHull_four_eq_union_of_crossing hx, Set.union_comm, Set.insert_union,
    Set.singleton_union, Set.insert_comm c.val b.val]

theorem union_eq : T.region ∪ U.region = q.triangleA.region ∪ q.triangleC.region :=
  q.old_union.trans q.new_union.symm

theorem old_vertices_union :
    (T.vertices : Set Pt) ∪ U.vertices = {a.val, b.val, c.val, d.val} := by
  rw [q.first.vertices_union q.second, Set.pair_comm d.val c.val]

theorem new_vertices_union :
    (q.triangleA.vertices : Set Pt) ∪ q.triangleC.vertices = {a.val, b.val, c.val, d.val} := by
  rw [q.vertices_triangleA, q.vertices_triangleC, Set.insert_union, Set.union_insert,
    Set.union_self, Set.insert_comm c.val b.val]

def replacement : PolygonTriangulation {a.val, b.val, c.val, d.val} := by
  refine (PolygonTriangulation.single q.triangleA).glue (PolygonTriangulation.single q.triangleC)
    (Set.subset_union_left.trans q.new_vertices_union.subset)
    (Set.subset_union_right.trans q.new_vertices_union.subset) q.new_union.symm ?_
  simpa only [PolygonTriangulation.single, Finset.mem_singleton, forall_eq] using q.new_common_face

variable {V : Triangle}

@[simp] theorem mem_replacement :
    V ∈ q.replacement.triangles ↔ V = q.triangleA ∨ V = q.triangleC := by
  simp [replacement, PolygonTriangulation.glue, PolygonTriangulation.single]

theorem replacement_vertices_subset (hv : V ∈ q.replacement.triangles) : V.vertices ⊆ S := by
  have hs := (q.replacement.vertices_subset V hv).trans q.old_vertices_union.symm.subset
  exact Finset.coe_subset.mp (hs.trans (Set.union_subset
    (D.vertices_subset T q.first.mem) (D.vertices_subset U q.second.mem)))

theorem replacement_circumdisk (hv : V ∈ q.replacement.triangles) :
    V.circumdisk = T.circumdisk := by
  rcases q.mem_replacement.mp hv with rfl | rfl <;> rfl

theorem replacement_empty_disk (hv : V ∈ q.replacement.triangles) :
    ∀ p ∈ S, p ∉ V.circumdisk.openDisk := by
  rw [q.replacement_circumdisk hv]
  exact D.empty_disk T q.first.mem

theorem bd_subset (hv : V ∈ q.replacement.triangles) :
    ({b.val, d.val} : Set Pt) ⊆ V.vertices := by
  rw [← q.new_vertices_inter]
  rcases q.mem_replacement.mp hv with rfl | rfl
  · exact Set.inter_subset_left
  · exact Set.inter_subset_right

theorem replacement_disjoint : Disjoint q.replacement.triangles D.triangles := by
  refine Finset.disjoint_left.mpr fun V hv h => q.not_adj ⟨q.bd_ne, V, h, ?_⟩
  exact Set.pair_subset_iff.mp (q.bd_subset hv)

end FlipQuadrilateral

end DelaunayDirect.GPMotion
