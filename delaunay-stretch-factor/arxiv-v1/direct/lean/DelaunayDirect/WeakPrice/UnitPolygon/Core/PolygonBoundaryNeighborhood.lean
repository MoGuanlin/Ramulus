module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonHingeNeighborhood

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading Filter Topology

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {e : Sym2 ι} {u v w : P.vertices} {x y z : P.vertices → ℝ} {s t : Finset ι}

theorem exists_boundary_tip (he : e ∈ P.boundary) (heq : e = s(u.val, v.val)) :
    ∃ w : P.vertices, (boundaryFace he).val = {u.val, v.val, w.val} := by
  subst e
  obtain ⟨c, hc⟩ := exists_tip_of_side (boundaryFace he).property (side_boundaryFace he)
  have hv : c ∈ P.vertices :=
    mem_vertices.mpr ⟨_, (boundaryFace he).property, by rw [hc]; simp⟩
  exact ⟨⟨c, hv⟩, hc⟩

theorem exists_boundary_triple (he : e ∈ P.boundary) :
    ∃ u v w : P.vertices, e = s(u.val, v.val) ∧
      (boundaryFace he).val = {u.val, v.val, w.val} := by
  obtain ⟨u, v, _, heq, _⟩ := exists_segment_of_mem_edges (P.boundary_subset_edges he)
  obtain ⟨w, hf⟩ := exists_boundary_tip he heq
  exact ⟨u, v, w, heq, hf⟩

theorem mem_face_iff_of_mem_openBoundary (he : e ∈ P.boundary) (hx : x ∈ P.openEdge e)
    (f : P.faces) : x ∈ P.simplex f.val ↔ f = boundaryFace he := by
  rw [mem_simplex_iff_of_mem_openEdge (P.boundary_subset_edges he) hx, eq_boundaryFace_iff he]

theorem boundaryFace_mem_nhdsWithin (he : e ∈ P.boundary) (hx : x ∈ P.openEdge e) :
    P.simplex (boundaryFace he).val ∈ 𝓝[P.realization] x := by
  apply mem_nhdsWithin_realization_of_faces
  intro f hf
  rw [(mem_face_iff_of_mem_openBoundary he hx f).mp hf]

theorem convex_openEdge (he : e ∈ P.edges) : Convex ℝ (P.openEdge e) := by
  obtain ⟨u, v, _, heq, _⟩ := exists_segment_of_mem_edges he
  rw [openEdge_eq_openSegment he heq]
  exact convex_openSegment _ _

theorem map_develop_nhdsWithin_simplex
    (hX : AffineIndepOn ℝ X {v : P.vertices | v.val ∈ s}) (hx : x ∈ P.simplex s) :
    map (P.develop X) (𝓝[P.simplex s] x) = 𝓝[P.develop X '' P.simplex s] (P.develop X x) := by
  rw [nhdsWithin_eq_map_subtypeVal hx, map_map, ← Set.range_domRestrict]
  exact (isClosedEmbedding_develop_simplex hX).isEmbedding.map_nhds_eq ⟨x, hx⟩

theorem isExtreme_simplex (h : P.simplex s ⊆ P.simplex t) :
    IsExtreme ℝ (P.simplex t) (P.simplex s) := by
  refine ⟨h, ?_⟩
  rintro y hy z hz x hx ⟨a, b, ha, hb, _, rfl⟩
  refine ⟨hy.1, hy.2.1, fun v hv => ?_⟩
  have he : a * y v + b * z v = 0 := hx.2.2 v hv
  have hzero := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hy.1 v))
    (mul_nonneg hb.le (hz.1 v))).mp he
  exact (mul_eq_zero.mp hzero.1).resolve_left ha.ne'

theorem Nondegenerate.segment_subset_boundary_of_contact (hX : P.Nondegenerate X)
    (he : e ∈ P.boundary) (hx : x ∈ P.openEdge e) (hy : y ∈ P.simplex (boundaryFace he).val)
    (hz : z ∈ P.simplex (boundaryFace he).val)
    (hm : P.develop X x ∈ openSegment ℝ (P.develop X y) (P.develop X z)) :
    segment ℝ y z ⊆ P.simplex e.toFinset := by
  have hs := isExtreme_simplex (edge_subset_face (side_boundaryFace he))
  have h := (develop_mem_openSegment_iff (hX _) hy hz (hs.subset hx.1)).mp hm
  exact (P.convex_simplex _).segment_subset (hs.left_mem_of_mem_openSegment hy hz hx.1 h)
    (hs.right_mem_of_mem_openSegment hy hz hx.1 h)

theorem Nondegenerate.exists_boundary_contact_nhds (hX : P.Nondegenerate X)
    (he : e ∈ P.boundary) (hx : x ∈ P.openEdge e) :
    ∃ U ∈ 𝓝[P.realization] x, ∀ y ∈ U, ∀ z ∈ U,
      P.develop X x ∈ openSegment ℝ (P.develop X y) (P.develop X z) →
        segment ℝ y z ⊆ P.openEdge e := by
  have hv := (Set.finite_range P.vertex).isClosed.isOpen_compl.mem_nhds hx.2
  refine ⟨_, inter_mem (boundaryFace_mem_nhdsWithin he hx) (mem_nhdsWithin_of_mem_nhds hv), ?_⟩
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ hm
  have hs := hX.segment_subset_boundary_of_contact he hx hy hz hm
  exact (convex_openEdge (P.boundary_subset_edges he)).segment_subset
    ⟨hs (left_mem_segment ..), hy'⟩ ⟨hs (right_mem_segment ..), hz'⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
