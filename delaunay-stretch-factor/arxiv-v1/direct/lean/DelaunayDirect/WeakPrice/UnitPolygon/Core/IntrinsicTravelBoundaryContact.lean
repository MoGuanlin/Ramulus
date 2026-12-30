module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelStraightness

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open Filter Topology
open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y : P.vertices → ℝ} {γ : Path x y} {e e' : Sym2 ι} {u v : P.vertices} {r s t : I}

structure IsStraightLift (X : P.vertices → Point) (γ : Path x y) : Prop where
  range_subset : Set.range γ ⊆ P.realization
  map_eq : γ.map (P.develop X).continuous = Path.segment (P.develop X x) (P.develop X y)

theorem IsStraightLift.mem (h : IsStraightLift X γ) (t : I) : γ t ∈ P.realization :=
  h.range_subset (Set.mem_range_self t)

theorem IsStraightLift.tendsto_nhdsWithin (h : IsStraightLift X γ) (t : I) :
    Tendsto γ (𝓝 t) (𝓝[P.realization] (γ t)) :=
  tendsto_nhdsWithin_iff.mpr ⟨γ.continuous.continuousAt, .of_forall h.mem⟩

theorem IsStraightLift.develop_apply (h : IsStraightLift X γ) (t : I) :
    P.develop X (γ t) = AffineMap.lineMap (P.develop X x) (P.develop X y) t.val :=
  congrArg (fun p : Path (P.develop X x) (P.develop X y) => p t) h.map_eq

theorem IsStraightLift.develop_mem_openSegment (h : IsStraightLift X γ)
    (hrs : r < s) (hst : s < t) :
    P.develop X (γ s) ∈ openSegment ℝ (P.develop X (γ r)) (P.develop X (γ t)) := by
  rw [h.develop_apply, h.develop_apply, h.develop_apply, ← image_openSegment]
  exact Set.mem_image_of_mem _ (Ioo_subset_openSegment ⟨hrs, hst⟩)

theorem closure_openEdge (he : e ∈ P.edges) : closure (P.openEdge e) = P.simplex e.toFinset := by
  obtain ⟨u, v, _, heq, hs⟩ := exists_segment_of_mem_edges he
  rw [openEdge_eq_openSegment he heq, closure_openSegment, hs]

theorem range_subset_edge_of_mapsTo_openEdge (he : e ∈ P.edges)
    (hm : Set.MapsTo γ (Set.Ioo 0 1) (P.openEdge e)) : Set.range γ ⊆ P.simplex e.toFinset := by
  have hc := hm.closure γ.continuous
  rw [closure_Ioo zero_ne_one, ← unitInterval.univ_eq_Icc, closure_openEdge he] at hc
  exact Set.range_subset_iff.mpr fun t => hc (Set.mem_univ t)

structure FollowsEdge (γ : Path x y) (e : Sym2 ι) : Prop where
  mem_edges : e ∈ P.edges
  mapsTo : Set.MapsTo γ (Set.Ioo 0 1) (P.openEdge e)
  eq_segment : γ = Path.segment x y

theorem FollowsEdge.range_subset (h : FollowsEdge γ e) : Set.range γ ⊆ P.simplex e.toFinset :=
  range_subset_edge_of_mapsTo_openEdge h.mem_edges h.mapsTo

theorem FollowsEdge.unique (h : FollowsEdge γ e) (h' : FollowsEdge γ e') : e = e' := by
  obtain ⟨t, ht⟩ := Set.nonempty_Ioo.mpr (show (0 : I) < 1 from zero_lt_one)
  exact (mem_edge_iff_of_mem_openEdge h'.mem_edges (h'.mapsTo ht) e).mp (h.mapsTo ht).1

theorem image_segment_Ioo (x y : P.vertices → ℝ) :
    Path.segment x y '' Set.Ioo 0 1 = openSegment ℝ x y := by
  change (AffineMap.lineMap x y ∘ (Subtype.val : I → ℝ)) '' _ = _
  rw [Set.image_comp, Set.image_subtypeVal_Ioo, openSegment_eq_image_lineMap]
  rfl

theorem FollowsEdge.of_vertices (h : FollowsEdge γ e)
    (hx : x = P.vertex u) (hy : y = P.vertex v) (huv : u ≠ v) :
    e = s(u.val, v.val) ∧ Set.range γ = P.simplex e.toFinset ∧
      γ '' Set.Ioo 0 1 = P.openEdge e := by
  have hu : P.vertex u ∈ P.simplex e.toFinset := hx ▸ h.range_subset γ.source_mem_range
  have hv : P.vertex v ∈ P.simplex e.toFinset := hy ▸ h.range_subset γ.target_mem_range
  have he := (Sym2.mem_and_mem_iff (Subtype.coe_ne_coe.mpr huv)).mp
    ⟨Sym2.mem_toFinset.mp (vertex_mem_simplex.mp hu),
      Sym2.mem_toFinset.mp (vertex_mem_simplex.mp hv)⟩
  refine ⟨he, ?_, ?_⟩
  · rw [h.eq_segment, Path.range_segment, hx, hy, he, Sym2.toFinset_mk_eq, simplex_pair]
  · rw [h.eq_segment, image_segment_Ioo, hx, hy, openEdge_eq_openSegment h.mem_edges he]

theorem IsStraightLift.followsEdge_of_mapsTo (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (he : e ∈ P.edges)
    (hm : Set.MapsTo γ (Set.Ioo 0 1) (P.openEdge e)) : FollowsEdge γ e := by
  have hs := range_subset_edge_of_mapsTo_openEdge he hm
  have hl := (P.convex_simplex _).segment_subset (hs γ.source_mem_range) (hs γ.target_mem_range)
  rw [← Path.range_segment] at hl
  refine ⟨he, hm, Path.ext (funext fun t => hX.injOn_edge he
    (hs (Set.mem_range_self t)) (hl (Set.mem_range_self t)) ?_)⟩
  exact (h.develop_apply t).trans (develop_lineMap X x y t).symm

theorem IsStraightLift.followsEdge_of_locally (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (hv : ∀ s ∈ Set.Ioo (0 : I) 1, γ s ∉ Set.range P.vertex)
    (he : e ∈ P.edges) (ht : t ∈ Set.Ioo 0 1) (hx : γ t ∈ P.openEdge e)
    (hl : ∀ s ∈ Set.Ioo (0 : I) 1, γ s ∈ P.openEdge e → ∀ᶠ r in 𝓝 s, γ r ∈ P.openEdge e) :
    FollowsEdge γ e := by
  let A := γ ⁻¹' P.simplex e.toFinset
  have hc : IsClosed A := (P.isClosed_simplex _).preimage γ.continuous
  have ho : IsOpen (Set.Ioo 0 1 ∩ A) := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    filter_upwards [isOpen_Ioo.mem_nhds hs.1, hl s hs.1 ⟨hs.2, hv s hs.1⟩] with r hr he'
    exact ⟨hr, he'.1⟩
  have hs := isPreconnected_Ioo.subset_of_closure_inter_subset ho ⟨t, ht, ht, hx.1⟩
    (fun _ hr => ⟨hr.2, closure_minimal Set.inter_subset_right hc hr.1⟩)
  exact h.followsEdge_of_mapsTo hX he fun s h' => ⟨(hs h').2, hv s h'⟩

theorem IsStraightLift.eventually_mem_openEdge_of_boundary_contact (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (he : e ∈ P.boundary) (ht : t ∈ Set.Ioo 0 1)
    (hx : γ t ∈ P.openEdge e) : ∀ᶠ s in 𝓝 t, γ s ∈ P.openEdge e := by
  obtain ⟨U, hU, hc⟩ := hX.exists_boundary_contact_nhds he hx
  have hu := h.tendsto_nhdsWithin t hU
  obtain ⟨l, r, ⟨hlt, htr⟩, hs⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht.1⟩ ⟨1, ht.2⟩).mp hu
  obtain ⟨a, hla, hat⟩ := exists_between hlt
  obtain ⟨b, htb, hbr⟩ := exists_between htr
  have ha : γ a ∈ U := hs ⟨hla, hat.trans htr⟩
  have hb : γ b ∈ U := hs ⟨hlt.trans htb, hbr⟩
  filter_upwards [hu] with s hsu
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hc _ hsu _ hb (h.develop_mem_openSegment hst htb) (left_mem_segment ..)
  · exact hx
  · exact hc _ ha _ hsu (h.develop_mem_openSegment hat hts) (right_mem_segment ..)

theorem IsStraightLift.followsEdge_of_boundary_contact (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (hv : ∀ s ∈ Set.Ioo (0 : I) 1, γ s ∉ Set.range P.vertex)
    (he : e ∈ P.boundary) (ht : t ∈ Set.Ioo 0 1) (hx : γ t ∈ P.openEdge e) :
    FollowsEdge γ e :=
  h.followsEdge_of_locally hX hv (P.boundary_subset_edges he) ht hx
    fun _ hs => h.eventually_mem_openEdge_of_boundary_contact hX he hs

theorem IsStraightLift.boundary_or_interior (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (hv : ∀ s ∈ Set.Ioo (0 : I) 1, γ s ∉ Set.range P.vertex) :
    (∃! e, e ∈ P.boundary ∧ FollowsEdge γ e) ∨ Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion := by
  by_cases hb : ∃ t ∈ Set.Ioo (0 : I) 1, γ t ∈ P.boundaryRegion
  · obtain ⟨t, ht, hb⟩ := hb
    obtain ⟨e, he, hm⟩ := mem_boundaryRegion.mp hb
    have hf := h.followsEdge_of_boundary_contact hX hv he ht ⟨hm, hv t ht⟩
    exact .inl ⟨e, ⟨he, hf⟩, fun _ h' => h'.2.unique hf⟩
  · exact .inr fun t ht => ⟨h.mem t, fun hm => hb ⟨t, ht, hm⟩⟩

namespace IsMinimizingPath

variable (h : IsMinimizingPath X γ) (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
  {a b c : Set.Icc 0 (intrinsicDist X x y)}

include ho

theorem isStraightLift_arcSubpath (hab : a ≤ b) (hv : Disjoint (Set.Ioo a b) (h.vertexTimes hX)) :
    IsStraightLift X (h.arcSubpath hX a b) :=
  ⟨h.range_arcSubpath_subset hX a b, h.map_develop_arcSubpath hX ho hab hv⟩

end IsMinimizingPath

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
