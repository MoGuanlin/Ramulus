import DelaunayChains.IntegerCoordinates.BoundarySubdivision
import DelaunayChains.IntegerCoordinates.FanGeometry

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {c z : Pt}
variable {S : Finset Pt} {e e' : Sym2 S}

def fanRegion (c : Pt) (e : Sym2 S) : Set Pt := ⋃ p ∈ edgeSegment e, segment ℝ c p

theorem fanRegion_mk (c : Pt) (a b : S) :
    fanRegion c s(a, b) = convexHull ℝ {c, a.val, b.val} :=
  (convexHull_triple_eq_union ..).symm

theorem mem_fanRegion : z ∈ fanRegion c e ↔ ∃ p ∈ edgeSegment e, z ∈ segment ℝ c p := by
  simp only [fanRegion, Set.mem_iUnion, exists_prop]

theorem convex_fanRegion (c : Pt) (e : Sym2 S) : Convex ℝ (fanRegion c e) := by
  induction e using Sym2.inductionOn with
  | _ a b => rw [fanRegion_mk]; exact convex_convexHull ..

theorem fanRegion_subset_hull (hc : c ∈ interior (convexHull ℝ (S : Set Pt))) (e : Sym2 S) :
    fanRegion c e ⊆ convexHull ℝ (S : Set Pt) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [fanRegion_mk]
    exact convexHull_min (Set.insert_subset_iff.mpr ⟨interior_subset hc, Set.pair_subset
      (subset_convexHull ℝ _ a.property) (subset_convexHull ℝ _ b.property)⟩)
      (convex_convexHull ℝ _)

theorem frontier_mem_fanRegion_iff (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (he : e ∈ boundaryEdges S) (hz : z ∈ frontier (convexHull ℝ (S : Set Pt))) :
    z ∈ fanRegion c e ↔ z ∈ edgeSegment e := by
  rw [mem_fanRegion]
  refine ⟨?_, fun h => ⟨z, h, right_mem_segment ..⟩⟩
  rintro ⟨q, hq, hm⟩
  rwa [frontier_eq_of_mem_segment (convex_convexHull ℝ _) hc hz
    (boundaryEdge_subset_frontier he hq).1 hm]

theorem fanRegion_triangle (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (he : e ∈ boundaryEdges S) :
    ∃ T : Triangle, T.region = fanRegion c e ∧
      T.vertices = (insert c (hullSites S)).filter (· ∈ fanRegion c e) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hn : ¬Collinear ℝ ({c, a.val, b.val} : Set Pt) := by
      rw [Set.insert_comm]
      exact (mem_boundaryEdges.mp he).not_collinear hc
    obtain ⟨T, ht⟩ := exists_triangle_of_not_collinear hn
    have hr : T.region = fanRegion c s(a, b) := by
      rw [Triangle.region, ht, coe_insert, coe_insert, coe_singleton, fanRegion_mk]
    have hs : T.vertices ⊆ insert c (hullSites S) := by
      rw [ht]
      exact insert_subset_insert c (insert_subset
        (mem_hullSites.mpr ⟨a.property, boundaryEdge_subset_frontier he (left_mem_segment ..)⟩)
        (singleton_subset_iff.mpr (mem_hullSites.mpr
          ⟨b.property, boundaryEdge_subset_frontier he (right_mem_segment ..)⟩)))
    refine ⟨T, hr, Subset.antisymm (fun z hz => mem_filter.mpr
      ⟨hs hz, hr ▸ T.vertex_mem_region hz⟩) ?_⟩
    intro z hz
    obtain ⟨hz, hm⟩ := mem_filter.mp hz
    rw [ht, mem_insert, mem_insert, mem_singleton]
    rcases mem_insert.mp hz with h | h
    · exact Or.inl h
    obtain ⟨hsz, hf⟩ := mem_hullSites.mp h
    have hu : (⟨z, hsz⟩ : S) ∈ s(a, b) :=
      (site_mem_boundaryEdge_iff he).mp ((frontier_mem_fanRegion_iff hc he hf).mp hm)
    exact Or.inr ((Sym2.mem_iff.mp hu).imp (congrArg Subtype.val) (congrArg Subtype.val))

variable (D : DelaunayTriangulation S)
include D

theorem fanRegion_cover (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (z : Pt) (hz : z ∈ convexHull ℝ (S : Set Pt)) :
    ∃ e ∈ boundaryEdges S, z ∈ fanRegion c e := by
  obtain ⟨p, hp, hzp⟩ := exists_frontier_segment (convex_convexHull ℝ _)
    (S.finite_toSet.isCompact_convexHull ℝ) hc hz
  obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.mp (frontier_eq_boundaryEdges D ▸ hp)
  exact ⟨e, he, mem_fanRegion.mpr ⟨p, hm, hzp⟩⟩

theorem fanRegion_inter_subset (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (he : e ∈ boundaryEdges S) (he' : e' ∈ boundaryEdges S) (hne : e ≠ e') :
    ∃ q ∈ convexHull ℝ (S : Set Pt), fanRegion c e ∩ fanRegion c e' ⊆ segment ℝ c q := by
  have hq : ∃ q ∈ convexHull ℝ (S : Set Pt), ∀ u : S, u ∈ e → u ∈ e' → u.val = q := by
    by_cases h : ∃ u : S, u ∈ e ∧ u ∈ e'
    · obtain ⟨a, ha, ha'⟩ := h
      refine ⟨a.val, subset_convexHull ℝ _ a.property, fun u hu hu' => ?_⟩
      by_contra hn
      have hua := Subtype.coe_ne_coe.mp hn
      exact hne (((Sym2.mem_and_mem_iff hua).mp ⟨hu, ha⟩).trans
        ((Sym2.mem_and_mem_iff hua).mp ⟨hu', ha'⟩).symm)
    exact ⟨c, interior_subset hc, fun u hu hu' => (h ⟨u, hu, hu'⟩).elim⟩
  obtain ⟨q, hq, huniq⟩ := hq
  refine ⟨q, hq, ?_⟩
  rintro z ⟨hz, hz'⟩
  by_cases heq : z = c
  · rw [heq]; exact left_mem_segment ..
  obtain ⟨a, ha, hza⟩ := mem_fanRegion.mp hz
  obtain ⟨b, hb, hzb⟩ := mem_fanRegion.mp hz'
  have hr := existsUnique_frontier_ray (convex_convexHull ℝ _)
    (S.finite_toSet.isCompact_convexHull ℝ) hc (sub_ne_zero.mpr heq)
  have hab : a = b := hr.unique
    ⟨boundaryEdge_subset_frontier he ha, (mem_segment_iff_wbtw.mp hza).sameRay_vsub_left⟩
    ⟨boundaryEdge_subset_frontier he' hb, (mem_segment_iff_wbtw.mp hzb).sameRay_vsub_left⟩
  obtain ⟨u, hu, hu', hau⟩ := boundaryEdges_inter D he he' hne ⟨ha, hab.symm ▸ hb⟩
  rwa [hau, huniq u hu hu'] at hza

end DelaunayChains.IntegerCoordinates
