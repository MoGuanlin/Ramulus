import DelaunayChains.IntegerCoordinates.BoundaryFan

namespace DelaunayChains.IntegerCoordinates
open Finset MeasureTheory Real
open scoped Classical EuclideanGeometry

variable {S : Finset Pt} {c p : Pt} {e e' : Sym2 S} (D : DelaunayTriangulation S)
include D

theorem directions_eq_fan (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    directions p (convexHull ℝ (S : Set Pt)) =
      ⋃ e ∈ (boundaryEdges S).filter (p ∈ fanRegion c ·), directions p (fanRegion c e) := by
  have hclosed (e) (he : e ∈ boundaryEdges S) : IsClosed (fanRegion c e) := by
    obtain ⟨T, ht, _⟩ := fanRegion_triangle hc he
    rw [← ht]
    exact T.isClosed_region
  ext u
  rw [Set.mem_iUnion₂]
  constructor
  · intro hu
    obtain ⟨e, he, hm, h⟩ := exists_incident_of_direction (F := fanRegion c)
      (convex_convexHull ℝ _) hp hclosed (fanRegion_cover D hc) hu
    exact ⟨e, mem_filter.mpr ⟨he, hm⟩, h⟩
  rintro ⟨e, _, r, hr, hz⟩
  exact ⟨r, hr, fanRegion_subset_hull hc e hz⟩

theorem fan_aeDisjoint (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (hp : p ∈ insert c (hullSites S))
    (he : e ∈ (boundaryEdges S).filter (p ∈ fanRegion c ·))
    (he' : e' ∈ (boundaryEdges S).filter (p ∈ fanRegion c ·)) (hne : e ≠ e') :
    AEDisjoint volume (directions p (fanRegion c e)) (directions p (fanRegion c e')) := by
  obtain ⟨he, hm⟩ := mem_filter.mp he
  obtain ⟨he', hm'⟩ := mem_filter.mp he'
  obtain ⟨q, hq, hs⟩ := fanRegion_inter_subset D hc he he' hne
  rcases mem_insert.mp hp with rfl | hp
  · exact directions_aeDisjoint (convex_fanRegion ..) (convex_fanRegion ..) hm hm' hs
  have hpq := frontier_eq_of_mem_segment (convex_convexHull ℝ _) hc (mem_hullSites.mp hp).2
    (subset_closure hq) (hs ⟨hm, hm'⟩)
  rw [← hpq, segment_symm] at hs
  exact directions_aeDisjoint (convex_fanRegion ..) (convex_fanRegion ..) hm hm' hs

theorem fan_measure (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (hp : p ∈ insert c (hullSites S)) :
    volume.real (directions p (convexHull ℝ (S : Set Pt))) =
      ∑ e ∈ boundaryEdges S with p ∈ fanRegion c e, volume.real (directions p (fanRegion c e)) := by
  have hpk : p ∈ convexHull ℝ (S : Set Pt) := by
    rcases mem_insert.mp hp with rfl | h
    · exact interior_subset hc
    exact subset_convexHull ℝ _ (mem_hullSites.mp h).1
  rw [directions_eq_fan D hc hpk]
  refine measureReal_biUnion_finset₀ (fun _ he _ he' hne =>
    fan_aeDisjoint D hc hp he he' hne) ?_
  intro e he
  obtain ⟨he, hm⟩ := mem_filter.mp he
  obtain ⟨T, hr, hv⟩ := fanRegion_triangle hc he
  rw [← hr]
  exact (measurableSet_directions_region (T := T) (p := p)
    (hv.symm ▸ mem_filter.mpr ⟨hp, hm⟩)).nullMeasurableSet

theorem angleSum_boundary_pair {u v w : S} (hc : c ∈ interior (convexHull ℝ (S : Set Pt)))
    (hv : s(u, v) ∈ boundaryEdges S) (hw : s(u, w) ∈ boundaryEdges S) (hne : v ≠ w) :
    angleSum D u.val = ∠ c u.val v.val + ∠ c u.val w.val := by
  have hf := boundaryEdge_subset_frontier hv (left_mem_segment ..)
  have hu : u.val ∈ hullSites S := mem_hullSites.mpr ⟨u.property, hf⟩
  have hd : s(u, v) ≠ s(u, w) := mt Sym2.congr_right.mp hne
  have hpair : (boundaryEdges S).filter (u.val ∈ fanRegion c ·) = {s(u, v), s(u, w)} := by
    have heq : (boundaryEdges S).filter (u.val ∈ fanRegion c ·) =
        (boundaryEdges S).filter (u ∈ ·) := filter_congr fun _ he =>
      (frontier_mem_fanRegion_iff hc he hf).trans (site_mem_boundaryEdge_iff he)
    rw [heq, eq_comm]
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hv, Sym2.mem_mk_left ..⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw, Sym2.mem_mk_left ..⟩))) ?_
    rw [card_boundaryEdges_at D hu, card_pair_eq_two_iff.mpr hd]
  have hang (a : S) (ha : s(u, a) ∈ boundaryEdges S) :
      volume.real (directions u.val (fanRegion c s(u, a))) = ∠ c u.val a.val := by
    have hn : ¬Collinear ℝ ({c, u.val, a.val} : Set Pt) := by
      rw [Set.insert_comm]
      exact (mem_boundaryEdges.mp ha).not_collinear hc
    rw [fanRegion_mk, Set.insert_comm c u.val]
    exact (directions_triangle hn).2
  rw [angleSum_eq_measure D u.property, fan_measure D hc (mem_insert_of_mem hu),
    hpair, sum_pair hd, hang v hv, hang w hw]

theorem angleSum_of_straight {u v w : S}
    (hv : s(u, v) ∈ boundaryEdges S) (hw : s(u, w) ∈ boundaryEdges S)
    (h : Sbtw ℝ v.val u.val w.val) : angleSum D u.val = π := by
  obtain ⟨c, hc⟩ := hull_interior_nonempty D
  rw [angleSum_boundary_pair D hc hv hw (Subtype.coe_ne_coe.mp h.left_ne_right)]
  exact EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi c h.angle₁₂₃_eq_pi

theorem sum_fan_measure (hc : c ∈ interior (convexHull ℝ (S : Set Pt))) :
    (∑ p ∈ insert c (hullSites S), volume.real (directions p (convexHull ℝ (S : Set Pt)))) =
      (hullSites S).card * π := by
  rw [← card_boundaryEdges D, ← nsmul_eq_mul, ← sum_const]
  refine (sum_congr rfl (fun _ hp => fan_measure D hc hp)).trans ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨T, hr, hv⟩ := fanRegion_triangle hc he
  rw [← sum_filter, ← hv, ← hr]
  exact sum_faceAngle T

theorem boundary_angle_sum :
    ∑ p ∈ hullSites S, angleSum D p = ((hullSites S).card - 2 : ℝ) * π := by
  obtain ⟨c, hc⟩ := hull_interior_nonempty D
  have hn : c ∉ hullSites S := fun h => (mem_hullSites.mp h).2.2 hc
  have h := sum_fan_measure D hc
  rw [sum_insert hn, directions_of_interior hc, Measure.real,
    AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le] at h
  rw [sum_congr rfl (fun _ hp => angleSum_eq_measure D (mem_hullSites.mp hp).1)]
  linarith only [h]

theorem card_triangles_add :
    D.triangles.card + 2 + (hullSites S).card = 2 * S.card := by
  have h := angle_count D
  rw [boundary_angle_sum D] at h
  apply Nat.cast_injective (R := ℝ)
  push_cast
  apply mul_left_cancel₀ Real.pi_pos.ne'
  linarith only [h]

theorem card_triangles : D.triangles.card = 2 * S.card - 2 - (hullSites S).card := by
  have := card_triangles_add D
  omega

end DelaunayChains.IntegerCoordinates
