module

public import DelaunayDirect.LowerGP.FaceCrossing
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

variable {x v a b : Point}

theorem det₂_neg_right (u v : Point) : det₂ u (-v) = -det₂ u v := by
  simp only [det₂, PiLp.neg_apply, mul_neg, neg_sub_neg, neg_sub]

namespace RayCrossing

theorem Generic.neg (h : Generic x v a b) : Generic x (-v) a b := by
  refine ⟨h.off, ?_, ?_, ?_⟩ <;> rw [det₂_neg_right, neg_ne_zero]
  · exact h.src
  · exact h.dst
  · exact h.transverse

theorem Generic.direction_ne_zero (h : Generic x v a b) : v ≠ 0 := by
  rintro rfl
  exact h.transverse (by simp [det₂])

theorem exists_frontier_hit {C : Set Point} (hb : Bornology.IsBounded C)
    (hx : x ∈ C) (hv : v ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ x + t • v ∈ frontier C := by
  let r : Ici (0 : ℝ) → Point := fun t => x + t.val • v
  have hr : Continuous r := continuous_const.add (continuous_subtypeVal.smul continuous_const)
  have h₀ : (r ⁻¹' C).Nonempty := ⟨⟨0, le_rfl⟩, by simpa [r] using hx⟩
  obtain ⟨R, hR, hs⟩ := hb.subset_ball_lt 0 x
  have ht := div_pos hR (norm_pos_iff.mpr hv)
  have hn : r ⁻¹' C ≠ univ := by
    refine (ne_univ_iff_exists_notMem _).mpr ⟨⟨_, ht.le⟩, fun hm => ?_⟩
    have hl := Metric.mem_ball.mp (hs hm)
    change dist (x + (R / ‖v‖) • v) x < R at hl
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at hl
    exact hl.false
  have : PreconnectedSpace (Ici (0 : ℝ)) := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_Ici
  obtain ⟨t, hf⟩ := nonempty_frontier_iff.mpr ⟨h₀, hn⟩
  exact ⟨t.val, t.property, hr.frontier_preimage_subset C hf⟩

end RayCrossing

namespace RhombusSort.Sorted

open RayCrossing

variable {n : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S} {w : List ℝ}
    {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w) {G J : Face D.Vertex}

include H

theorem boundary_segment_subset_hull (hg : G ∈ D.boundary) :
    segment ℝ (D.site G.src).point (D.site G.dst).point ⊆ boundaryHull D.site D.boundary :=
  (convex_boundaryHull ..).segment_subset (mem_boundaryHull (List.mem_map_of_mem hg))
    (mem_boundaryHull (H.built.closed.closed_vertices.mem_iff.mp (List.mem_map_of_mem hg)))

theorem boundary_exit_isGreatest (hg : G ∈ D.boundary) (hc : (G.map D.site).crossing x v = 1) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ openSegment ℝ (D.site G.src).point (D.site G.dst).point ∧
      IsGreatest {u : ℝ | x + u • v ∈ boundaryHull D.site D.boundary} t := by
  obtain ⟨hd, t, ht, hm⟩ := crossing_eq_one_iff_exit.mp hc
  have hs := openSegment_subset_segment ℝ (D.site G.src).point (D.site G.dst).point hm
  refine ⟨t, ht, hm, H.boundary_segment_subset_hull hg hs, ?_⟩
  intro u hu
  have hle := (H.boundary_support hg hu).1
  rw [orient_from_hit hs] at hle
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hle hd)

theorem boundary_eq_of_exit (hg : G ∈ D.boundary) (hj : J ∈ D.boundary)
    (hc : (G.map D.site).crossing x v = 1) (hc' : (J.map D.site).crossing x v = 1) : G = J := by
  obtain ⟨t, _, ht, hmax⟩ := H.boundary_exit_isGreatest hg hc
  obtain ⟨u, _, hu, hmax'⟩ := H.boundary_exit_isGreatest hj hc'
  rw [hmax'.unique hmax] at hu
  by_contra hne
  exact Set.disjoint_left.mp (H.boundary_disjoint_openSegments hg hj hne) ht hu

theorem crossing_eq_one_of_mem (hx : x ∈ boundaryHull D.site D.boundary)
    (hg : G ∈ D.boundary) (hc : (G.map D.site).crossing x v ≠ 0) :
    (G.map D.site).crossing x v = 1 := by
  rcases crossing_cases x v (D.site G.src).point (D.site G.dst).point with h | h | h
  · exact ((H.boundary_support hg hx).1.not_gt (crossing_eq_neg_one_iff.mp h).1).elim
  · exact (hc h).elim
  · exact h

theorem existsUnique_boundary_exit (hx : x ∈ boundaryHull D.site D.boundary)
    (hv : ∀ G ∈ D.boundary, Generic x v (D.site G.src).point (D.site G.dst).point) :
    ∃! i : Fin D.boundary.length, ((D.boundary.get i).map D.site).crossing x v = 1 := by
  obtain ⟨J, hj, _⟩ := H.exists_boundary_right x
  obtain ⟨t, ht, hf⟩ := exists_frontier_hit (isCompact_boundaryHull ..).isBounded hx
    (hv J hj).direction_ne_zero
  rw [H.frontier_eq_range_boundaryParam, H.built.mem_range_boundaryParam_iff] at hf
  obtain ⟨G, hg, hm⟩ := hf
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
  have hi := hv _ hg
  have hn := hi.crossing_ne_zero_iff.mpr
    ⟨t, ht.lt_of_ne (hi.time_ne_zero hm).symm, hi.mem_segment_iff.mp hm⟩
  have hc := H.crossing_eq_one_of_mem hx hg hn
  refine ⟨i, hc, fun j h => ?_⟩
  exact (H.built.nodup.of_map Face.src).get_inj_iff.mp
    (H.boundary_eq_of_exit (D.boundary.get_mem j) hg h hc)

theorem boundaryCrossing_eq_one_of_mem (hx : x ∈ boundaryHull D.site D.boundary)
    (hv : ∀ G ∈ D.boundary, Generic x v (D.site G.src).point (D.site G.dst).point) :
    D.boundaryCrossing x v = 1 := by
  obtain ⟨i, hi, hu⟩ := H.existsUnique_boundary_exit hx hv
  rw [boundaryCrossing_eq_sum_get, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact hi
  · intro j _ hji
    by_contra hn
    exact hji (hu j (H.crossing_eq_one_of_mem hx (D.boundary.get_mem j) hn))

theorem boundaryCrossing_eq_zero_of_outward (hg : G ∈ D.boundary)
    (hx : 0 < orient (D.site G.src).point (D.site G.dst).point x)
    (hd : 0 ≤ det₂ ((D.site G.dst).point - (D.site G.src).point) v) :
    D.boundaryCrossing x v = 0 := by
  rw [boundaryCrossing_eq_sum_get]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hn
  obtain ⟨_, t, ht, hm⟩ := crossing_ne_zero_iff.mp hn
  have hy := H.boundary_segment_subset_hull (D.boundary.get_mem i)
    (openSegment_subset_segment ℝ _ _ hm)
  have hle := (H.boundary_support hg hy).1
  rw [orient_ray] at hle
  exact (add_pos_of_pos_of_nonneg hx (mul_nonneg ht.le hd)).not_ge hle

theorem boundaryCrossing_eq_zero_of_notMem (hx : x ∉ boundaryHull D.site D.boundary)
    (hv : ∀ G ∈ D.faceSides, Generic x v (D.site G.src).point (D.site G.dst).point) :
    D.boundaryCrossing x v = 0 := by
  obtain ⟨G, hg, hn⟩ := not_forall₂.mp (mt H.mem_boundaryHull_iff.mpr hx)
  have hp := lt_of_not_ge hn
  rcases (hv G (H.built.boundary_mem_faceSides hg)).transverse.lt_or_gt with hd | hd
  · rw [H.built.boundaryCrossing_eq_of_generic hv (w := -v) (fun J hj => (hv J hj).neg)]
    apply H.boundaryCrossing_eq_zero_of_outward hg hp
    rw [det₂_neg_right]
    exact (neg_pos.mpr hd).le
  · exact H.boundaryCrossing_eq_zero_of_outward hg hp hd.le

open scoped Classical

theorem polygon_crossing
    (hv : ∀ G ∈ D.faceSides, Generic x v (D.site G.src).point (D.site G.dst).point) :
    D.boundaryCrossing x v = if x ∈ boundaryHull D.site D.boundary then 1 else 0 := by
  split_ifs with hx
  · exact H.boundaryCrossing_eq_one_of_mem hx
      (fun G hg => hv G (H.built.boundary_mem_faceSides hg))
  · exact H.boundaryCrossing_eq_zero_of_notMem hx hv

variable (hoff : ∀ G ∈ D.faceSides, x ∉ segment ℝ (D.site G.src).point (D.site G.dst).point)
include hoff

theorem existsUnique_face_interior_iff :
    (∃! i : Fin D.faces.length, x ∈ interior ((D.faces.get i).map D.site).hull) ↔
      x ∈ boundaryHull D.site D.boundary := by
  obtain ⟨v, _, hv, _⟩ := H.built.exists_generic_ray hoff
  rw [← H.built.boundaryCrossing_eq_one_iff hv, H.polygon_crossing hv]
  simp

theorem forall_notMem_face_interior_iff :
    (∀ i : Fin D.faces.length, x ∉ interior ((D.faces.get i).map D.site).hull) ↔
      x ∉ boundaryHull D.site D.boundary := by
  obtain ⟨v, _, hv, _⟩ := H.built.exists_generic_ray hoff
  rw [← H.built.boundaryCrossing_eq_zero_iff hv, H.polygon_crossing hv]
  simp

theorem mem_boundaryHull_iff_exists_face :
    x ∈ boundaryHull D.site D.boundary ↔
      ∃ i : Fin D.faces.length, x ∈ ((D.faces.get i).map D.site).hull := by
  rw [← not_iff_not, ← H.forall_notMem_face_interior_iff hoff, not_exists]
  exact forall_congr' fun i => not_congr (H.built.mem_interior_face_iff hoff (D.faces.get_mem i))

end RhombusSort.Sorted

end DelaunayDirect.LowerGP
