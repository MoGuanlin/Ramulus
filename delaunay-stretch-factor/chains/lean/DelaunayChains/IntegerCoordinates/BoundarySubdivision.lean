import DelaunayChains.IntegerCoordinates.BoundaryEdges
import DelaunayChains.IntegerCoordinates.FanAngles
import DelaunayChains.ChainReduction.SegmentIntersections

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {S : Finset Pt} {u v : S} {e e' : Sym2 S} {z : Pt} {T : Triangle}

def edgeSegment : Sym2 S → Set Pt :=
  Sym2.lift ⟨fun a b => segment ℝ a.val b.val, fun _ _ => segment_symm ..⟩

@[simp] theorem edgeSegment_mk : edgeSegment s(u, v) = segment ℝ u.val v.val := rfl

theorem boundaryEdge_subset_frontier (he : e ∈ boundaryEdges S) :
    edgeSegment e ⊆ frontier (convexHull ℝ (S : Set Pt)) := by
  induction e using Sym2.inductionOn with
  | _ a b => exact (mem_boundaryEdges.mp he).segment_subset_frontier a.property b.property

theorem site_mem_boundaryEdge_iff (he : e ∈ boundaryEdges S) :
    u.val ∈ edgeSegment e ↔ u ∈ e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [edgeSegment_mk, Sym2.mem_iff]
    refine ⟨fun hu => ?_, ?_⟩
    · by_contra! hn
      exact Set.disjoint_left.mp (mem_boundaryEdges.mp he).clear
        (mem_openSegment_of_ne_left_right (Subtype.coe_ne_coe.mpr hn.1.symm)
          (Subtype.coe_ne_coe.mpr hn.2.symm) hu) u.property
    rintro (rfl | rfl)
    exacts [left_mem_segment .., right_mem_segment ..]

private theorem step_from_nonsite (h : BoundaryStep S u.val v.val)
    (hz : z ∈ segment ℝ u.val v.val) (hn : z ∉ S) : BoundaryStep S z v.val := by
  obtain ⟨f, hf, he⟩ := h.support
  have hze : f z = f u.val := (convex_hyperplane f.toLinearMap.isLinear (f u.val)).segment_subset
    (show f u.val = f u.val from rfl) he hz
  have hne := ne_of_mem_of_not_mem v.property hn
  refine ⟨hne.symm, Set.disjoint_left.mpr ?_, f, hf.of_eq hze, he.trans hze.symm⟩
  intro x hx hs
  have hw := mem_segment_iff_wbtw.mp hz
  have hw' := mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hx)
  have hvx : v.val ≠ x := by
    rintro rfl
    exact hne.symm (right_mem_openSegment_iff.mp hx)
  exact Set.disjoint_left.mp h.clear (mem_openSegment_of_ne_left_right
    (hw.trans_right_ne hw' (ne_of_mem_of_not_mem u.property hn)) hvx
    (hw.trans_right hw').mem_segment) hs

variable (D : DelaunayTriangulation S)
include D

theorem boundaryEdge_unique (he : e ∈ boundaryEdges S) (he' : e' ∈ boundaryEdges S)
    (hz : z ∈ edgeSegment e) (hz' : z ∈ edgeSegment e') (hn : z ∉ S) : e = e' := by
  obtain ⟨a, b, _, hab⟩ := boundarySteps_pair D (boundaryEdge_subset_frontier he hz)
  have eq {d : Sym2 S} (hd : d ∈ boundaryEdges S) (hm : z ∈ edgeSegment d) : s(a, b) = d := by
    induction d using Sym2.inductionOn with
    | _ x y =>
      have h := mem_boundaryEdges.mp hd
      rw [edgeSegment_mk] at hm
      apply (Sym2.mem_and_mem_iff (Subtype.coe_ne_coe.mp h.ne)).mp
      rw [Sym2.mem_iff, Sym2.mem_iff, ← hab, ← hab]
      exact ⟨step_from_nonsite h.symm (by rwa [segment_symm]) hn, step_from_nonsite h hm hn⟩
  exact (eq he hz).symm.trans (eq he' hz')

theorem boundaryEdges_inter (he : e ∈ boundaryEdges S) (he' : e' ∈ boundaryEdges S)
    (hne : e ≠ e') (hz : z ∈ edgeSegment e ∩ edgeSegment e') :
    ∃ p : S, p ∈ e ∧ p ∈ e' ∧ z = p.val := by
  have hs : z ∈ S := by_contra fun hn => hne (boundaryEdge_unique D he he' hz.1 hz.2 hn)
  exact ⟨⟨z, hs⟩, (site_mem_boundaryEdge_iff he).mp hz.1,
    (site_mem_boundaryEdge_iff he').mp hz.2, rfl⟩

theorem boundaryEdge_of_mem_region (ht : T ∈ D.triangles)
    (hz : z ∈ frontier (convexHull ℝ (S : Set Pt))) (hn : z ∉ S) (hm : z ∈ T.region) :
    ∃ a b : S, s(a, b) ∈ boundaryEdges S ∧ z ∈ edgeSegment s(a, b) ∧
      a.val ∈ T.vertices ∧ b.val ∈ T.vertices := by
  obtain ⟨f, hf⟩ := exists_support D hz
  let K := convexHull ℝ (S : Set Pt)
  let X := f.toExposed K
  let t := T.vertices.filter (· ∈ X)
  have hX : IsExposed ℝ K X := ContinuousLinearMap.toExposed.isExposed
  have hcv : Convex ℝ X := hX.convex (convex_convexHull ℝ _)
  have hv : (T.vertices : Set Pt) ⊆ K :=
    (coe_subset.mpr (D.vertices_subset T ht)).trans (subset_convexHull ℝ _)
  have hsub : T.region ⊆ K := convexHull_mono (coe_subset.mpr (D.vertices_subset T ht))
  have hzk := hsub hm
  have hzt : z ∈ convexHull ℝ (t : Set Pt) := by
    have he : (t : Set Pt) = (T.vertices : Set Pt) ∩ X := coe_filter _ _
    rw [he, ← ChainReduction.convexHull_inter_of_isExtreme (convex_convexHull ℝ _)
      hcv hX.isExtreme hv]
    exact ⟨hm, hzk, hf.2⟩
  have hlo : 1 < t.card := by
    by_contra! h
    obtain ⟨w, hw⟩ := convexHull_nonempty_iff.mp ⟨z, hzt⟩
    have he : z = w := convexHull_min (fun x hx => card_le_one.mp h x hx w hw)
      (convex_singleton w) hzt
    exact hn (he.symm ▸ D.vertices_subset T ht (mem_filter.mp hw).1)
  have hhi : t.card < 3 := by
    rw [← T.card_vertices]
    refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
    obtain ⟨y, hy⟩ := region_interior_nonempty T
    have hy' : y ∈ X := convexHull_min (fun _ hx => (mem_filter.mp (h hx)).2) hcv
      (interior_subset hy)
    exact (hf.lt_of_interior (interior_mono hsub hy)).not_ge (hy'.2 z hzk)
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show t.card = 2 by omega)
  have ha := mem_filter.mp (show a ∈ t by simp [he])
  have hb := mem_filter.mp (show b ∈ t by simp [he])
  let u : S := ⟨a, D.vertices_subset T ht ha.1⟩
  let v : S := ⟨b, D.vertices_subset T ht hb.1⟩
  have hadj : D.graph.Adj u v := ⟨Subtype.coe_ne_coe.mp hab, T, ht, ha.1, hb.1⟩
  have hsup : Supports S a f := ⟨hf.1, ha.2.2⟩
  rw [he, coe_insert, coe_singleton, convexHull_pair] at hzt
  exact ⟨u, v, mem_boundaryEdges.mpr ⟨hab, D.disjoint_openSegment_sites_of_adj hadj, f,
    hsup, le_antisymm (ha.2.2 b hb.2.1) (hb.2.2 a ha.2.1)⟩, hzt, ha.1, hb.1⟩

theorem frontier_eq_boundaryEdges :
    frontier (convexHull ℝ (S : Set Pt)) = ⋃ e ∈ boundaryEdges S, edgeSegment e := by
  refine Set.Subset.antisymm (fun z hz => Set.mem_iUnion₂.mpr ?_)
    (Set.iUnion₂_subset_iff.mpr fun _ he => boundaryEdge_subset_frontier he)
  by_cases hs : z ∈ S
  · obtain ⟨a, _, _, ha⟩ := boundarySteps_pair D hz
    exact ⟨s(⟨z, hs⟩, a), mem_boundaryEdges.mpr ((ha a).mpr (.inl rfl)), left_mem_segment ..⟩
  have hzk := frontier_subset_iff_isClosed.mpr (S.finite_toSet.isClosed_convexHull ℝ) hz
  obtain ⟨T, ht, hm⟩ := D.cover z hzk
  obtain ⟨a, b, he, h, _⟩ := boundaryEdge_of_mem_region D ht hz hs hm
  exact ⟨s(a, b), he, h⟩

theorem boundaryGraph_le : boundaryGraph S ≤ D.graph := by
  intro u v h
  have he : s(u, v) ∈ boundaryEdges S := mem_boundaryEdges.mpr h
  have hm : midpoint ℝ u.val v.val ∈ edgeSegment s(u, v) := midpoint_mem_segment ..
  have hz := boundaryEdge_subset_frontier he hm
  have hn := Set.disjoint_left.mp (mem_boundaryEdges.mp he).clear (midpoint_mem_openSegment ..)
  obtain ⟨T, ht, hT⟩ := D.cover _ (frontier_subset_iff_isClosed.mpr
    (S.finite_toSet.isClosed_convexHull ℝ) hz)
  obtain ⟨a, b, hab, hm', ha, hb⟩ := boundaryEdge_of_mem_region D ht hz hn hT
  rw [← D.graph.mem_edgeSet, boundaryEdge_unique D he hab hm hm' hn, D.graph.mem_edgeSet]
  exact ⟨Subtype.coe_ne_coe.mp (mem_boundaryEdges.mp hab).ne, T, ht, ha, hb⟩

theorem boundaryGraph_degree (u : S) :
    (boundaryGraph S).degree u = if u.val ∈ hullSites S then 2 else 0 := by
  split_ifs with h
  · obtain ⟨a, b, hab, hmem⟩ := boundarySteps_pair D (mem_hullSites.mp h).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_eq_two.mpr ⟨a, b, hab, ?_⟩
    ext v
    rw [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
    exact hmem v
  rw [SimpleGraph.degree_eq_zero]
  intro v he
  exact h (mem_hullSites.mpr ⟨u.property, boundaryEdge_subset_frontier
    (mem_boundaryEdges.mpr he) (left_mem_segment ..)⟩)

theorem card_boundaryEdges_at (hu : u.val ∈ hullSites S) :
    ((boundaryEdges S).filter fun e => u ∈ e).card = 2 := by
  rw [boundaryEdges, ← SimpleGraph.incidenceFinset_eq_filter,
    SimpleGraph.card_incidenceFinset_eq_degree, boundaryGraph_degree D, ite_eq_left hu]

theorem card_boundaryEdges : (boundaryEdges S).card = (hullSites S).card := by
  have hsub : hullSites S ⊆ S := fun _ hp => (mem_hullSites.mp hp).1
  have hsum := (boundaryGraph S).sum_degrees_eq_twice_card_edges
  simp_rw [boundaryGraph_degree D] at hsum
  rw [sum_coe_sort S (fun p => if p ∈ hullSites S then 2 else (0 : ℕ)), ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const, smul_eq_mul, mul_comm] at hsum
  exact Nat.mul_left_cancel (by decide : 0 < 2) hsum.symm

end DelaunayChains.IntegerCoordinates
