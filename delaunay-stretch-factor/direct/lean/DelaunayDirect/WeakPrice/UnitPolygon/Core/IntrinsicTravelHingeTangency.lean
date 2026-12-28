module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelBoundaryContact

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading Filter Topology
open scoped Affine unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {d : P.dual.Dart} {i j u v : P.vertices} {x y : P.vertices → ℝ} {γ : Path x y} {s t : I}

def hingeLine (X : P.vertices → Point) (d : P.dual.Dart) : AffineSubspace ℝ Point :=
  affineSpan ℝ (P.develop X '' closedHinge d)

theorem hingeLine_eq_line (X : P.vertices → Point) (d : P.dual.Dart)
    (he : (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = s(i.val, j.val)) :
    hingeLine X d = line[ℝ, X i, X j] := by
  rw [hingeLine, develop_image_closedHinge X d he, ← convexHull_pair, affineSpan_convexHull]

theorem develop_mem_hingeLine (X : P.vertices → Point) (hx : x ∈ closedHinge d) :
    P.develop X x ∈ hingeLine X d :=
  subset_affineSpan ℝ _ (Set.mem_image_of_mem _ hx)

theorem Nondegenerate.mem_hingeLine_iff_side_eq_zero (hX : P.Nondegenerate X)
    (he : (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = s(i.val, j.val)) {Z : Point} :
    Z ∈ hingeLine X d ↔ side (X i) (X j) Z = 0 := by
  rw [hingeLine_eq_line X d he]
  constructor
  · intro hz
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    simp [side_lineMap]
  · intro hz
    have hne := dist_pos.mp (hX.edge_pos (he ▸ hinge_mem_edges d : s(i.val, j.val) ∈ P.edges))
    exact (side_eq_zero_iff_collinear.mp hz).mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hne

private theorem mem_base_of_side_eq_zero {A B C Z : Point} (hn : side A B C ≠ 0)
    (hz : Z ∈ convexHull ℝ ({A, B, C} : Set Point)) (he : side A B Z = 0) :
    Z ∈ segment ℝ A B := by
  by_contra h
  have hp := (side_mul_pos_iff_notMem_base hn hz).mpr h
  rw [he, zero_mul] at hp
  exact lt_irrefl _ hp

theorem Nondegenerate.mem_closedHinge_iff_mem_hingeLine (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hx : x ∈ hingePair d) :
    x ∈ closedHinge d ↔ P.develop X x ∈ hingeLine X d := by
  refine ⟨develop_mem_hingeLine X, fun hz => (hX.develop_mem_closedHinge_iff ho hx).mp ?_⟩
  obtain ⟨i, j, k, l, he, hf, hg, hne⟩ := exists_adjacent_triples d.adj
  have ht := ho i j k l (hf ▸ d.fst.property) (hg ▸ d.snd.property) hne
  have hs := (hX.mem_hingeLine_iff_side_eq_zero (d := d) he).mp hz
  have hm := Set.mem_image_of_mem (P.develop X) hx
  rw [develop_image_hingePair, hf, hg, develop_image_triple, develop_image_triple] at hm
  rw [develop_image_closedHinge X d he]
  rcases hm with hm | hm
  · exact mem_base_of_side_eq_zero (left_ne_zero_of_mul ht.ne) hm hs
  · exact mem_base_of_side_eq_zero (right_ne_zero_of_mul ht.ne) hm hs

theorem Nondegenerate.eventually_mem_openHinge_iff (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hx : x ∈ openHinge d) :
    ∀ᶠ y in 𝓝[P.realization] x, y ∈ openHinge d ↔ P.develop X y ∈ hingeLine X d := by
  have hv := (Set.finite_range P.vertex).isClosed.isOpen_compl.mem_nhds hx.2
  filter_upwards [hingePair_mem_nhdsWithin hx, mem_nhdsWithin_of_mem_nhds hv] with y hy hy'
  exact (and_iff_left (show y ∉ Set.range P.vertex from hy')).trans
    (hX.mem_closedHinge_iff_mem_hingeLine ho hy)

namespace IsStraightLift

theorem develop_mem_hingeLine_of_endpoints (h : IsStraightLift X γ)
    (hx : P.develop X x ∈ hingeLine X d) (hy : P.develop X y ∈ hingeLine X d) (t : I) :
    P.develop X (γ t) ∈ hingeLine X d := by
  rw [h.develop_apply]
  exact AffineMap.lineMap_mem _ hx hy

theorem followsEdge_of_hinge_tangency (h : IsStraightLift X γ) (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hv : ∀ s ∈ Set.Ioo (0 : I) 1, γ s ∉ Set.range P.vertex)
    (ht : t ∈ Set.Ioo 0 1) (hm : γ t ∈ openHinge d)
    (hx : P.develop X x ∈ hingeLine X d) (hy : P.develop X y ∈ hingeLine X d) :
    FollowsEdge γ (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val := by
  apply h.followsEdge_of_locally hX hv (hinge_mem_edges d) ht hm
  intro s _ hs
  filter_upwards [(h.tendsto_nhdsWithin s).eventually
    (hX.eventually_mem_openHinge_iff ho (d := d) hs)] with r hr
  exact hr.mpr (h.develop_mem_hingeLine_of_endpoints hx hy r)

theorem isMinimizingPath (h : IsStraightLift X γ) : IsMinimizingPath X γ := by
  refine ⟨h.range_subset, ?_⟩
  rw [developedPathLength, h.map_eq, length_segment_eq_edist, edist_dist,
    intrinsicDist_eq_dist_of_straight_lift γ h.range_subset h.map_eq]

theorem endpoints_mem_hingeLine_of_two_hits (h : IsStraightLift X γ) (hX : P.Nondegenerate X)
    (hst : s ≠ t) (hs : P.develop X (γ s) ∈ hingeLine X d)
    (ht : P.develop X (γ t) ∈ hingeLine X d) :
    P.develop X x ∈ hingeLine X d ∧ P.develop X y ∈ hingeLine X d := by
  obtain ⟨i, j, _, he, _⟩ := exists_segment_of_mem_edges (hinge_mem_edges d)
  rw [hX.mem_hingeLine_iff_side_eq_zero (d := d) he, h.develop_apply, side_lineMap] at hs ht
  have heq := (AffineMap.lineMap_eq_lineMap_iff.mp (hs.trans ht.symm)).resolve_right
    (Subtype.coe_ne_coe.mpr hst)
  rw [heq, AffineMap.lineMap_same_apply] at hs
  exact ⟨(hX.mem_hingeLine_iff_side_eq_zero he).mpr (heq.trans hs),
    (hX.mem_hingeLine_iff_side_eq_zero he).mpr hs⟩

theorem mem_hingeLine_iff_eq_of_not_followsEdge (h : IsStraightLift X γ)
    (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (hv : ∀ s ∈ Set.Ioo (0 : I) 1, γ s ∉ Set.range P.vertex)
    (ht : t ∈ Set.Ioo 0 1) (hm : γ t ∈ openHinge d)
    (hne : ¬ FollowsEdge γ (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val) (s : I) :
    P.develop X (γ s) ∈ hingeLine X d ↔ s = t := by
  have ht' := develop_mem_hingeLine X hm.1
  refine ⟨fun hs => ?_, fun he => he.symm ▸ ht'⟩
  by_contra hst
  obtain ⟨hx, hy⟩ := h.endpoints_mem_hingeLine_of_two_hits hX hst hs ht'
  exact hne (h.followsEdge_of_hinge_tangency hX ho hv ht hm hx hy)

theorem followsEdge_of_two_hinge_hits (h : IsStraightLift X γ) (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hv : ∀ s ∈ Set.Ioo (0 : I) 1, γ s ∉ Set.range P.vertex)
    (ht : t ∈ Set.Ioo 0 1) (hm : γ t ∈ openHinge d) (hst : s ≠ t) (hs : γ s ∈ closedHinge d) :
    FollowsEdge γ (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val := by
  by_contra hne
  exact hst ((h.mem_hingeLine_iff_eq_of_not_followsEdge hX ho hv ht hm hne s).mp
    (develop_mem_hingeLine X hs))

end IsStraightLift

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
