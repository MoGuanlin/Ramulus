module

public import DelaunayDirect.GPMotion.FanWinding
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Module

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry Filter Topology
open scoped Classical Real CoordinatePlane

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle}
    {i j u v : S} {b r z : Pt} {s : SignType}

theorem iUnion_vertexSector_eq_univ_iff (D : DelaunayTriangulation S) (i : S) :
    (⋃ T ∈ vertexTriangles D i, vertexSector T i) = Set.univ ↔
      i.val ∈ interior (convexHull ℝ (S : Set Pt)) := by
  refine ⟨fun he => ?_, iUnion_vertexSector_eq_univ D⟩
  have hc : Continuous fun z : Pt => z - i.val := continuous_id.sub continuous_const
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(hc.tendsto' i.val 0 (sub_self _)).eventually (eventually_vertexFan D i)]
    with z hz
  obtain ⟨T, hT, hd⟩ := Set.mem_iUnion₂.mp (Set.eq_univ_iff_forall.mp he (z - i.val))
  have ht := (mem_vertexTriangles.mp hT).1
  have hm := (hz T ht).mpr ⟨hT, hd⟩
  rw [sub_add_cancel] at hm
  exact convexHull_mono (D.vertices_subset T ht) hm

theorem exists_exterior_fanReference (D : DelaunayTriangulation S)
    (hi : i.val ∉ interior (convexHull ℝ (S : Set Pt))) :
    ∃ r, FanReference D i r ∧ -r ∉ ⋃ T ∈ vertexTriangles D i, vertexSector T i := by
  have hc : IsClosed (⋃ T ∈ vertexTriangles D i, vertexSector T i) := by
    refine isClosed_biUnion_finset fun T hT => ?_
    obtain ⟨_, _, h⟩ := exists_incidentTriangle_at_vertex hT
    exact h.isClosed_vertexSector
  obtain ⟨d, hd⟩ := Set.nonempty_compl.mpr (mt (iUnion_vertexSector_eq_univ_iff D i).mp hi)
  exact (dense_fanReference D i).exists_mem_open (hc.isOpen_compl.preimage continuous_neg)
    ⟨-d, by rwa [Set.mem_preimage, neg_neg]⟩

theorem vertexAngleSum_pos (D : DelaunayTriangulation S) (i : S) :
    0 < vertexAngleSum D i Subtype.val := by
  obtain ⟨T, ht, hi⟩ := D.uses_sites i.val i.property
  refine Finset.sum_pos ?_ ⟨T, mem_vertexTriangles.mpr ⟨ht, hi⟩⟩
  intro U hU
  obtain ⟨u, v, h⟩ := exists_incidentTriangle_at_vertex hU
  rw [h.triangleAngleAt_eq]
  exact angle_pos_of_not_collinear (by rw [Set.insert_comm]; exact h.noncollinear)

theorem FanReference.eventually_vertexAngleSum_of_exterior (hr : FanReference D i r)
    (he : -r ∉ ⋃ T ∈ vertexTriangles D i, vertexSector T i) :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), vertexAngleSum D i p =
      (∑ j ∈ fanEndpoints D i (-1), fanArg r (p j - p i)) -
      (∑ j ∈ fanEndpoints D i 1, fanArg r (p j - p i)) := by
  filter_upwards [hr.eventually_vertexAngleSum] with p hp
  rw [hp, add_eq_left]
  exact Finset.sum_eq_zero fun T ht => ite_eq_right fun hd =>
    he (Set.mem_iUnion₂.mpr ⟨T, ht, interior_subset hd⟩)

theorem fanEndpoints_eq_iff_interior (D : DelaunayTriangulation S) (i : S) :
    fanEndpoints D i 1 = fanEndpoints D i (-1) ↔
      i.val ∈ interior (convexHull ℝ (S : Set Pt)) := by
  refine ⟨fun he => ?_, fun hi => fanEndpoints_eq_of_interior D hi 1⟩
  by_contra hi
  obtain ⟨r, hr, hout⟩ := exists_exterior_fanReference D hi
  have hz := (hr.eventually_vertexAngleSum_of_exterior hout).self_of_nhds
  rw [he, sub_self] at hz
  exact (vertexAngleSum_pos D i).ne' hz

def boundaryRays (D : DelaunayTriangulation S) (i : S) (s : SignType) : Finset S :=
  fanEndpoints D i s \ fanEndpoints D i (-s)

theorem mem_boundaryRays :
    j ∈ boundaryRays D i s ↔ j ∈ fanEndpoints D i s ∧
      midpoint ℝ i.val j.val ∉ interior (convexHull ℝ (S : Set Pt)) := by
  rw [boundaryRays, Finset.mem_sdiff]
  exact and_congr_right fun hj => (mem_neg_fanEndpoints_iff hj).not

theorem nonempty_boundaryRays (D : DelaunayTriangulation S)
    (hi : i.val ∉ interior (convexHull ℝ (S : Set Pt))) (hs : s ≠ 0) :
    (boundaryRays D i s).Nonempty := by
  refine Finset.sdiff_nonempty.mpr fun hsub => hi ((fanEndpoints_eq_iff_interior D i).mp ?_)
  have he := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_fanEndpoints D i (mt SignType.neg_eq_zero_iff.mp hs), card_fanEndpoints D i hs])
  rcases s.trichotomy with rfl | h | rfl
  · simpa only [neg_neg] using he.symm
  · exact (hs h).elim
  · exact he

theorem adj_of_mem_boundaryRays (hj : j ∈ boundaryRays D i s) : D.graph.Adj i j := by
  obtain ⟨_, _, h, _⟩ := mem_fanEndpoints.mp (mem_boundaryRays.mp hj).1
  exact h.adj

theorem notMem_interior_of_mem_boundaryRays (hj : j ∈ boundaryRays D i s) :
    i.val ∉ interior (convexHull ℝ (S : Set Pt)) := by
  intro hi
  have he := fanEndpoints_eq_of_interior D hi s
  exact (Finset.mem_sdiff.mp hj).2 (he ▸ (Finset.mem_sdiff.mp hj).1)

theorem reverse_mem_boundaryRays (hj : j ∈ boundaryRays D i s) :
    i ∈ boundaryRays D j (-s) := by
  obtain ⟨hf, hm⟩ := mem_boundaryRays.mp hj
  obtain ⟨T, b, h, hs⟩ := mem_fanEndpoints.mp hf
  rw [mem_boundaryRays, midpoint_comm]
  exact ⟨mem_fanEndpoints.mpr ⟨T, b, h.symm, by rw [← oangle_swap₁₂_sign, hs]⟩, hm⟩

theorem forcedGraph_adj_of_mem_boundaryRays (hj : j ∈ boundaryRays D i s) :
    (forcedGraph (Subtype.val : S → Pt)).Adj i j := by
  by_contra hn
  have ho := optionalGraph_adj_iff.mpr ⟨adj_of_mem_boundaryRays hj, hn⟩
  exact (mem_boundaryRays.mp hj).2
    (openSegment_subset_interior_of_optionalGraph_adj D ho (midpoint_mem_openSegment _ _))

theorem mem_union_boundaryRays :
    j ∈ boundaryRays D i 1 ∪ boundaryRays D i (-1) ↔ D.graph.Adj i j ∧
      midpoint ℝ i.val j.val ∉ interior (convexHull ℝ (S : Set Pt)) := by
  rw [Finset.mem_union, mem_boundaryRays, mem_boundaryRays, ← or_and_right,
    ← Finset.mem_union, union_fanEndpoints, SimpleGraph.mem_neighborFinset]

namespace IncidentTriangle

variable (h : IncidentTriangle D i j T b)
include h

theorem coord_nonneg_of_boundary
    (hm : midpoint ℝ i.val j.val ∉ interior (convexHull ℝ (S : Set Pt)))
    (hz : z ∈ convexHull ℝ (S : Set Pt)) : 0 ≤ h.basis.coord 0 z := by
  have hl := AffineMap.lineMap_continuous.tendsto' _ _
    (AffineMap.lineMap_apply_zero (k := ℝ) (midpoint ℝ i.val j.val) z)
  obtain ⟨t, ht, hall, ht'⟩ :=
    ((hl.eventually h.eventually_incident).and (eventually_lt_nhds zero_lt_one)).exists_gt
  have hq := (convex_convexHull ℝ _).segment_subset
    (convexHull_mono (D.vertices_subset T h.mem) h.midpoint_mem) hz
    (lineMap_mem_segment ℝ _ _ ⟨ht.le, ht'.le⟩)
  obtain ⟨U, hU, hu⟩ := D.cover _ hq
  have hc := card_incidentTriangles_eq_one D h.adj hm
  have he := Finset.card_le_one_iff.mp hc.le (hall U hU hu) h.incident
  subst U
  have hp := h.mem_region_iff.mp hu 0
  rwa [h.coord_lineMap, mul_nonneg_iff_of_pos_left ht] at hp

theorem coord_pos_of_boundary
    (hm : midpoint ℝ i.val j.val ∉ interior (convexHull ℝ (S : Set Pt)))
    (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) : 0 < h.basis.coord 0 z := by
  have hsub : convexHull ℝ (S : Set Pt) ⊆ h.basis.coord 0 ⁻¹' Set.Ici 0 :=
    fun _ hx => h.coord_nonneg_of_boundary hm hx
  have hp := interior_mono hsub hz
  rw [← (isOpenMap_barycentric_coord h.basis 0).preimage_interior_eq_interior_preimage
    (continuous_barycentric_coord h.basis 0), interior_Ici] at hp
  exact hp

theorem oangle_sign_eq_sign_coord_mul (z : Pt) :
    (∡ j.val i.val z).sign = SignType.sign (h.basis.coord 0 z) * (∡ j.val i.val b).sign := by
  have hs := h.basis.sum_coord_apply_eq_one z
  have he := h.basis.linear_combination_coord_eq_self z
  rw [Fin.sum_univ_three, add_comm (h.basis.coord 0 z), add_assoc] at hs
  rw [Fin.sum_univ_three, eq_sub_of_add_eq hs] at he
  change _ • b + _ • i.val + _ • j.val = z at he
  have hd : z - i.val = h.basis.coord 2 z • (j.val - i.val) +
      h.basis.coord 0 z • (b - i.val) :=
    sub_eq_iff_eq_add.mpr (he.symm.trans (by module))
  change (o.oangle (j.val - i.val) (z - i.val)).sign = _
  rw [hd, o.oangle_sign_smul_add_smul_right]
  rfl

end IncidentTriangle

theorem oangle_sign_of_mem_boundaryRays (hj : j ∈ boundaryRays D i s)
    (hz : z ∈ convexHull ℝ (S : Set Pt)) :
    (∡ j.val i.val z).sign = 0 ∨ (∡ j.val i.val z).sign = s := by
  obtain ⟨hf, hm⟩ := mem_boundaryRays.mp hj
  obtain ⟨T, b, h, hs⟩ := mem_fanEndpoints.mp hf
  rw [h.oangle_sign_eq_sign_coord_mul, hs]
  rcases (h.coord_nonneg_of_boundary hm hz).eq_or_lt with he | hp
  · left
    rw [← he, sign_zero, zero_mul]
  · right
    rw [sign_eq_one_iff.mpr hp, one_mul]

theorem oangle_sign_of_boundaryRay_interior (hj : j ∈ boundaryRays D i s)
    (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) : (∡ j.val i.val z).sign = s := by
  obtain ⟨hf, hm⟩ := mem_boundaryRays.mp hj
  obtain ⟨T, b, h, hs⟩ := mem_fanEndpoints.mp hf
  rw [h.oangle_sign_eq_sign_coord_mul, sign_eq_one_iff.mpr (h.coord_pos_of_boundary hm hz),
    one_mul, hs]

theorem eq_of_mem_boundaryRays (hu : u ∈ boundaryRays D i s) (hv : v ∈ boundaryRays D i s) :
    u = v := by
  have hs : s ≠ 0 := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hu).1
  have hzero : (∡ u.val i.val v.val).sign = 0 := by
    refine (oangle_sign_of_mem_boundaryRays hu (subset_convexHull ℝ _ v.property)).resolve_right
      fun he => ?_
    have h := oangle_sign_of_mem_boundaryRays hv (subset_convexHull ℝ _ u.property)
    rw [← oangle_swap₁₃_sign u.val i.val v.val, he, SignType.neg_eq_zero_iff,
      SignType.neg_eq_self_iff] at h
    exact hs (h.elim id id)
  rcases Real.Angle.sign_eq_zero_iff.mp hzero with he | he
  · exact eq_of_adj_sameRay (adj_of_mem_boundaryRays hu) (adj_of_mem_boundaryRays hv)
      (o.oangle_eq_zero_iff_sameRay.mp he)
  obtain ⟨z, hz⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_eq_top_iff_not_collinear.mpr D.noncollinear)
  have hne : z ≠ i.val := fun e => notMem_interior_of_mem_boundaryRays hu (e ▸ hz)
  have h := oangle_sign_of_boundaryRay_interior hu hz
  rw [(oangle_eq_pi_iff_sbtw.mp he).oangle_eq_add_pi_left hne, Real.Angle.sign_add_pi,
    oangle_sign_of_boundaryRay_interior hv hz, SignType.neg_eq_self_iff] at h
  exact (hs h).elim

theorem boundaryRays_eq_singleton (hj : j ∈ boundaryRays D i s) :
    boundaryRays D i s = {j} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun _ hk => eq_of_mem_boundaryRays hk hj⟩

theorem card_boundaryRays (D : DelaunayTriangulation S)
    (hi : i.val ∉ interior (convexHull ℝ (S : Set Pt))) (hs : s ≠ 0) :
    (boundaryRays D i s).card = 1 := by
  obtain ⟨j, hj⟩ := nonempty_boundaryRays D hi hs
  exact Finset.card_eq_one.mpr ⟨j, boundaryRays_eq_singleton hj⟩

theorem exists_boundaryRays (D : DelaunayTriangulation S)
    (hi : i.val ∉ interior (convexHull ℝ (S : Set Pt))) :
    ∃ u v : S, u ≠ v ∧ fanEndpoints D i 1 \ fanEndpoints D i (-1) = {u} ∧
      fanEndpoints D i (-1) \ fanEndpoints D i 1 = {v} := by
  obtain ⟨u, hu⟩ := nonempty_boundaryRays D hi (one_ne_zero : (1 : SignType) ≠ 0)
  obtain ⟨v, hv⟩ := nonempty_boundaryRays D hi (by decide : (-1 : SignType) ≠ 0)
  refine ⟨u, v, ?_, boundaryRays_eq_singleton hu, ?_⟩
  · rintro rfl
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).1
  · simpa only [boundaryRays, neg_neg] using boundaryRays_eq_singleton hv

end DelaunayDirect.GPMotion
