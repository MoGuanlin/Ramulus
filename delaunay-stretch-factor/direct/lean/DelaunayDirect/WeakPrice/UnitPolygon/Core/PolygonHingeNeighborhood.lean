module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonHingeDevelopment

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading Filter Topology

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {d : P.dual.Dart} {e : Sym2 ι} {u v : P.vertices} {x : P.vertices → ℝ}

def openEdge (P : Polygon ι) (e : Sym2 ι) : Set (P.vertices → ℝ) :=
  P.simplex e.toFinset \ Set.range P.vertex

theorem coords_pos_of_mem_openSegment (huv : u ≠ v)
    (hx : x ∈ openSegment ℝ (P.vertex u) (P.vertex v)) : 0 < x u ∧ 0 < x v := by
  obtain ⟨a, b, ha, hb, _, rfl⟩ := hx
  simp [vertex_apply_of_ne huv, vertex_apply_of_ne huv.symm, ha, hb]

theorem openEdge_eq_openSegment (he : e ∈ P.edges) (heq : e = s(u.val, v.val)) :
    P.openEdge e = openSegment ℝ (P.vertex u) (P.vertex v) := by
  subst e
  have huv := Subtype.coe_ne_coe.mp (edge_vertices he).1
  rw [openEdge, Sym2.toFinset_mk_eq, simplex_pair]
  refine Set.Subset.antisymm (fun y hy => mem_openSegment_of_ne_left_right
    (fun h => hy.2 ⟨u, h⟩) (fun h => hy.2 ⟨v, h⟩) hy.1) ?_
  intro y hy
  refine ⟨openSegment_subset_segment _ _ _ hy, ?_⟩
  rintro ⟨w, rfl⟩
  obtain ⟨hu, hv⟩ := coords_pos_of_mem_openSegment huv hy
  by_cases h : u = w
  · exact hv.ne' (vertex_apply_of_ne (h ▸ huv.symm))
  · exact hu.ne' (vertex_apply_of_ne h)

theorem mem_simplex_iff_of_mem_openEdge (he : e ∈ P.edges) (hx : x ∈ P.openEdge e)
    (s : Finset ι) : x ∈ P.simplex s ↔ e ∈ Geometry.faceSides s := by
  obtain ⟨u, v, huv, heq, _⟩ := exists_segment_of_mem_edges he
  rw [openEdge_eq_openSegment he heq] at hx
  rw [heq, Geometry.mk_mem_faceSides, and_iff_right (Subtype.coe_ne_coe.mpr huv)]
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := coords_pos_of_mem_openSegment huv hx
    exact ⟨of_not_not fun hn => hu.ne' (h.2.2 u hn), of_not_not fun hn => hv.ne' (h.2.2 v hn)⟩
  · rintro ⟨hu, hv⟩
    exact (P.convex_simplex s).openSegment_subset
      (vertex_mem_simplex.mpr hu) (vertex_mem_simplex.mpr hv) hx

def openHinge (d : P.dual.Dart) : Set (P.vertices → ℝ) :=
  closedHinge d \ Set.range P.vertex

@[simp] theorem openHinge_symm (d : P.dual.Dart) : openHinge d.symm = openHinge d := by
  rw [openHinge, closedHinge_symm, openHinge]

theorem openHinge_subset_hingePair (d : P.dual.Dart) : openHinge d ⊆ hingePair d :=
  fun _ hx => closedHinge_subset_hingePair d hx.1

theorem hinge_mem_edges (d : P.dual.Dart) :
    (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val ∈ P.edges :=
  (Finset.mem_filter.mp (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).property).1

theorem openHinge_eq_openSegment (d : P.dual.Dart)
    (he : (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = s(u.val, v.val)) :
    openHinge d = openSegment ℝ (P.vertex u) (P.vertex v) :=
  openEdge_eq_openSegment (hinge_mem_edges d) he

theorem develop_image_openHinge (X : P.vertices → Point) (d : P.dual.Dart)
    (he : (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = s(u.val, v.val)) :
    P.develop X '' openHinge d = openSegment ℝ (X u) (X v) := by
  rw [openHinge_eq_openSegment d he, develop_image_openSegment, develop_vertex, develop_vertex]

theorem mem_face_iff_of_mem_openHinge (hx : x ∈ openHinge d) (f : P.faces) :
    x ∈ P.simplex f.val ↔ f = d.fst ∨ f = d.snd := by
  rw [mem_simplex_iff_of_mem_openEdge (hinge_mem_edges d) hx, ← mem_dualEdge_iff]
  exact Sym2.mem_iff

theorem mem_nhdsWithin_realization_of_faces {S : Set (P.vertices → ℝ)}
    (h : ∀ f : P.faces, x ∈ P.simplex f.val → P.simplex f.val ⊆ S) :
    S ∈ 𝓝[P.realization] x := by
  rw [realization, nhdsWithin_iUnion, Filter.mem_iSup]
  intro f
  by_cases hx : x ∈ P.simplex f.val
  · exact mem_of_superset self_mem_nhdsWithin (h f hx)
  · rw [← (P.isClosed_simplex f.val).closure_eq, notMem_closure_iff_nhdsWithin_eq_bot] at hx
    rw [hx]
    exact mem_bot

theorem hingePair_mem_nhdsWithin (hx : x ∈ openHinge d) :
    hingePair d ∈ 𝓝[P.realization] x := by
  apply mem_nhdsWithin_realization_of_faces
  intro f hf
  rcases (mem_face_iff_of_mem_openHinge hx f).mp hf with rfl | rfl
  · exact Set.subset_union_left
  · exact Set.subset_union_right

theorem nhdsWithin_realization_eq_hingePair (hx : x ∈ openHinge d) :
    𝓝[P.realization] x = 𝓝[hingePair d] x :=
  le_antisymm (nhdsWithin_le_of_mem (hingePair_mem_nhdsWithin hx))
    (nhdsWithin_mono _ (hingePair_subset_realization d))

section Plane

variable {A B C D Z : Point}

theorem mem_triangle_iff_of_mem_openSector (hn : side A B C ≠ 0) (hs : Z ∈ openSector C A B) :
    Z ∈ convexHull ℝ ({A, B, C} : Set Point) ↔ 0 ≤ side A B Z * side A B C := by
  have h : triangleHeight C A B Z ≤ 1 ↔ 0 ≤ side A B Z * side A B C := by
    rw [triangleHeight_apply, sub_le_self_iff, div_nonneg_iff, mul_nonneg_iff]
  rw [Set.pair_comm B C, Set.insert_comm A C, ← h]
  exact ⟨fun hz => (triangleHeight_mem_Icc hn hz).2,
    fun hz => ((mem_triangle_sdiff_iff hn).mpr ⟨hs, hz⟩).1⟩

theorem triangle_union_mem_nhds_of_opposite (ho : side A B C * side A B D < 0)
    (hz : Z ∈ openSegment ℝ A B) :
    convexHull ℝ ({A, B, C} : Set Point) ∪ convexHull ℝ ({A, B, D} : Set Point) ∈ 𝓝 Z := by
  have hc := left_ne_zero_of_mul ho.ne
  have hd := right_ne_zero_of_mul ho.ne
  refine mem_of_superset (((isOpen_openSector hc).inter (isOpen_openSector hd)).mem_nhds
    ⟨openSegment_subset_openSector _ _ _ hz, openSegment_subset_openSector _ _ _ hz⟩) ?_
  rintro Y ⟨hyc, hyd⟩
  rw [Set.mem_union, mem_triangle_iff_of_mem_openSector hc hyc,
    mem_triangle_iff_of_mem_openSector hd hyd]
  by_contra! h
  have hp := mul_pos_of_neg_of_neg h.1 h.2
  rw [mul_mul_mul_comm] at hp
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) ho.le).not_gt hp

end Plane

theorem OppositeTips.develop_image_hingePair_mem_nhds (ho : P.OppositeTips X)
    (hx : x ∈ openHinge d) : P.develop X '' hingePair d ∈ 𝓝 (P.develop X x) := by
  obtain ⟨i, j, k, l, he, hf, hg, hne⟩ := exists_adjacent_triples d.adj
  have hk : {i.val, j.val, k.val} ∈ P.faces := hf ▸ d.fst.property
  have hl : {i.val, j.val, l.val} ∈ P.faces := hg ▸ d.snd.property
  rw [develop_image_hingePair, hf, hg, develop_image_triple, develop_image_triple]
  apply triangle_union_mem_nhds_of_opposite (ho i j k l hk hl hne)
  rw [← develop_image_openHinge X d he]
  exact Set.mem_image_of_mem _ hx

theorem Nondegenerate.map_develop_nhdsWithin_of_mem_openHinge (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hx : x ∈ openHinge d) :
    map (P.develop X) (𝓝[P.realization] x) = 𝓝 (P.develop X x) := by
  have hx' := openHinge_subset_hingePair d hx
  rw [nhdsWithin_realization_eq_hingePair hx, nhdsWithin_eq_map_subtypeVal hx', map_map,
    ← nhdsWithin_eq_nhds.mpr (ho.develop_image_hingePair_mem_nhds hx), ← Set.range_domRestrict]
  exact (isClosedEmbedding_develop_hingePair hX ho d).isEmbedding.map_nhds_eq ⟨x, hx'⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
