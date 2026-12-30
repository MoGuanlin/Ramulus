module

public import DelaunayDirect.GPMotion.VertexSector

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter Topology
open scoped Classical

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T U : Triangle}
    {i j u v : S} {d : Pt}

theorem eventually_mem_vertexTriangles (D : DelaunayTriangulation S) (i : S) :
    ∀ᶠ z in 𝓝 i.val, ∀ T ∈ D.triangles, z ∈ T.region → T ∈ vertexTriangles D i := by
  refine (eventually_all_finset D.triangles).mpr fun T hT => ?_
  by_cases hi : i.val ∈ T.region
  · obtain ⟨hl, hs⟩ := triangle_support D hT
    have hv := (LiftPlane.site_mem_convexHull_iff hl hs i.property).mp hi
    exact Eventually.of_forall fun _ _ => mem_vertexTriangles.mpr ⟨hT, hv⟩
  filter_upwards [T.isClosed_region.isOpen_compl.mem_nhds hi] with z hz
  exact fun ht => (hz ht).elim

theorem eventually_vertexFan (D : DelaunayTriangulation S) (i : S) :
    ∀ᶠ d in 𝓝 (0 : Pt), ∀ T ∈ D.triangles,
      d + i.val ∈ T.region ↔ T ∈ vertexTriangles D i ∧ d ∈ vertexSector T i := by
  have hc : Continuous fun d : Pt => d + i.val := continuous_id.add continuous_const
  have ht := (hc.tendsto' 0 i.val (zero_add _)).eventually (eventually_mem_vertexTriangles D i)
  have he : ∀ᶠ d in 𝓝 (0 : Pt), ∀ T ∈ vertexTriangles D i,
      d + i.val ∈ T.region ↔ d ∈ vertexSector T i := by
    refine (eventually_all_finset _).mpr fun T hT => ?_
    obtain ⟨_, _, h⟩ := exists_incidentTriangle_at_vertex hT
    exact h.eventually_mem_region_iff_vertexSector
  filter_upwards [ht, he] with d hd he T hT
  exact ⟨fun hz => ⟨hd T hT hz, (he T (hd T hT hz)).mp hz⟩,
    fun ⟨hv, hs⟩ => (he T hv).mpr hs⟩

theorem eventually_vertexFan_step (D : DelaunayTriangulation S) (i : S) (d : Pt) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ T ∈ D.triangles,
      t • d + i.val ∈ T.region ↔ T ∈ vertexTriangles D i ∧ d ∈ vertexSector T i := by
  have hc : Continuous fun t : ℝ => t • d := continuous_id.smul continuous_const
  have he := (hc.tendsto' 0 0 (zero_smul ℝ d)).eventually (eventually_vertexFan D i)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t he ht T hT
  rw [he T hT]
  refine and_congr_right fun hv => ?_
  obtain ⟨_, _, h⟩ := exists_incidentTriangle_at_vertex hv
  rw [h.mem_vertexSector_iff_coord, h.mem_vertexSector_iff_coord, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_nonneg_iff_of_pos_left (show 0 < t from ht),
    mul_nonneg_iff_of_pos_left (show 0 < t from ht)]

theorem mem_iUnion_vertexSector_iff (D : DelaunayTriangulation S) (i : S) (d : Pt) :
    d ∈ ⋃ T ∈ vertexTriangles D i, vertexSector T i ↔
      ∃ s : ℝ, 0 < s ∧ s • d + i.val ∈ convexHull ℝ (S : Set Pt) := by
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨T, hT, s, hs, hz⟩
    exact ⟨s, hs, convexHull_mono (D.vertices_subset T (mem_vertexTriangles.mp hT).1) hz⟩
  · rintro ⟨s, hs, hz⟩
    obtain ⟨t, he, ht, hts⟩ := ((eventually_vertexFan_step D i d).and
      (eventually_mem_nhdsWithin.and ((eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds))).exists
    have hq := (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ i.property) hz
      (lineMap_mem_segment ℝ _ _ ⟨div_nonneg (le_of_lt ht) hs.le, (div_le_one hs).mpr hts.le⟩)
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ hs.ne'] at hq
    obtain ⟨T, hT, ht'⟩ := D.cover _ hq
    obtain ⟨hv, hd⟩ := (he T hT).mp ht'
    exact ⟨T, hv, hd⟩

theorem iUnion_vertexSector_eq_univ (D : DelaunayTriangulation S)
    (hi : i.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    (⋃ T ∈ vertexTriangles D i, vertexSector T i) = Set.univ := by
  refine Set.eq_univ_of_forall fun d => (mem_iUnion_vertexSector_iff D i d).mpr ?_
  have hc : Continuous fun t : ℝ => t • d + i.val :=
    (continuous_id.smul continuous_const).add continuous_const
  exact ((hc.tendsto' 0 i.val (by simp)).eventually_mem (mem_interior_iff_mem_nhds.mp hi)).exists_gt

theorem eq_of_mem_interior_vertexSector (hT : T ∈ vertexTriangles D i)
    (hU : U ∈ vertexTriangles D i) (ht : d ∈ interior (vertexSector T i))
    (hu : d ∈ vertexSector U i) : T = U := by
  obtain ⟨u, v, h⟩ := exists_incidentTriangle_at_vertex hT
  obtain ⟨hU', hi⟩ := mem_vertexTriangles.mp hU
  obtain ⟨t, he, hpos⟩ := ((eventually_vertexFan_step D i d).and eventually_mem_nhdsWithin).exists
  have hz := (he T h.mem).mpr ⟨hT, interior_subset ht⟩
  have hz' := (he U hU').mpr ⟨hU, hu⟩
  have shared (k : Fin 3) (hk : k ≠ 0) (hp : 0 < (h.basis.coord k).linear d) :
      h.basis k ∈ U.vertices := by
    apply h.vertex_mem_of_coord_ne_zero hU' hz hz'
    rw [h.coord_add_vertex hk, map_smul, smul_eq_mul]
    exact (mul_pos hpos hp).ne'
  obtain ⟨hu', hv'⟩ := h.mem_interior_vertexSector_iff_coord.mp ht
  apply triangle_eq_of_vertices_eq
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [T.card_vertices, U.card_vertices])
  rw [← Finset.coe_subset, h.vertices]
  exact Set.insert_subset hi (Set.pair_subset (shared 1 (by decide) hu') (shared 2 (by decide) hv'))

theorem disjoint_interior_vertexSector (hT : T ∈ vertexTriangles D i)
    (hU : U ∈ vertexTriangles D i) (hne : T ≠ U) :
    Disjoint (interior (vertexSector T i)) (vertexSector U i) :=
  Set.disjoint_left.mpr fun _ ht hu => hne (eq_of_mem_interior_vertexSector hT hU ht hu)

theorem pairwiseDisjoint_interior_vertexSector (D : DelaunayTriangulation S) (i : S) :
    (vertexTriangles D i : Set Triangle).PairwiseDisjoint fun T => interior (vertexSector T i) :=
  fun _ ht _ hu hne => (disjoint_interior_vertexSector ht hu hne).mono_right interior_subset

theorem eq_of_adj_sameRay (hu : D.graph.Adj i u) (hv : D.graph.Adj i v)
    (hr : SameRay ℝ (u.val - i.val) (v.val - i.val)) : u = v := by
  by_contra hne
  rcases wbtw_total_of_sameRay_vsub_left (x := i.val) (y := u.val) (z := v.val) hr with h | h
  · exact site_notMem_openSegment_of_adj D hv u.property
      (mem_openSegment_of_ne_left_right (Subtype.val_injective.ne hu.ne)
        (Subtype.val_injective.ne (Ne.symm hne)) h.mem_segment)
  · exact site_notMem_openSegment_of_adj D hu v.property
      (mem_openSegment_of_ne_left_right (Subtype.val_injective.ne hv.ne)
        (Subtype.val_injective.ne hne) h.mem_segment)

theorem mem_frontier_vertexSector_iff_incident (hT : T ∈ vertexTriangles D i) :
    d ∈ frontier (vertexSector T i) ↔ ∃ j : S, D.graph.Adj i j ∧ T ∈ incidentTriangles D i j ∧
      SameRay ℝ d (j.val - i.val) := by
  obtain ⟨u, v, h⟩ := exists_incidentTriangle_at_vertex hT
  rw [h.mem_frontier_vertexSector_iff]
  constructor
  · rintro (hr | hr)
    · exact ⟨u, h.rotate.adj, h.rotate.incident, hr⟩
    · exact ⟨v, h.rotate.rotate.symm.adj, h.rotate.rotate.symm.incident, hr⟩
  · rintro ⟨j, hij, hj, hr⟩
    have he : j = i ∨ j = u ∨ j = v := by
      simpa [h.vertices] using (show j.val ∈ (T.vertices : Set Pt) from
        (mem_incidentTriangles.mp hj).2.2)
    rcases he with rfl | rfl | rfl
    · exact (hij.ne rfl).elim
    · exact Or.inl hr
    · exact Or.inr hr

theorem mem_vertexSector_iff_incident_of_sameRay (hT : T ∈ vertexTriangles D i)
    (hj : D.graph.Adj i j) (hd : d ≠ 0) (hr : SameRay ℝ d (j.val - i.val)) :
    d ∈ vertexSector T i ↔ T ∈ incidentTriangles D i j := by
  obtain ⟨_, _, h⟩ := exists_incidentTriangle_at_vertex hT
  constructor
  · intro ht
    obtain ⟨U, _, hU⟩ := exists_incidentTriangle_of_adj D hj
    have hU' : U ∈ vertexTriangles D i := mem_vertexTriangles.mpr ⟨hU.mem, hU.left⟩
    have hf := (mem_frontier_vertexSector_iff_incident hU').mpr ⟨j, hj, hU.incident, hr⟩
    obtain ⟨_, _, k⟩ := exists_incidentTriangle_at_vertex hU'
    rw [k.isClosed_vertexSector.frontier_eq] at hf
    have hn : d ∉ interior (vertexSector T i) := fun hp =>
      hf.2 (eq_of_mem_interior_vertexSector hT hU' hp hf.1 ▸ hp)
    obtain ⟨v, hiv, hv, hvd⟩ := (mem_frontier_vertexSector_iff_incident hT).mp
      (by rw [h.isClosed_vertexSector.frontier_eq]; exact ⟨ht, hn⟩)
    rwa [← eq_of_adj_sameRay hiv hj (hvd.symm.trans hr (fun e => (hd e).elim))]
  · intro ht
    have hf := (mem_frontier_vertexSector_iff_incident hT).mpr ⟨j, hj, ht, hr⟩
    rw [h.isClosed_vertexSector.frontier_eq] at hf
    exact hf.1

theorem mem_vertexSector_inter_iff (hT : T ∈ vertexTriangles D i)
    (hU : U ∈ vertexTriangles D i) (hne : T ≠ U) (hd : d ≠ 0) :
    d ∈ vertexSector T i ∩ vertexSector U i ↔
      ∃ j : S, D.graph.Adj i j ∧ T ∈ incidentTriangles D i j ∧
        U ∈ incidentTriangles D i j ∧ SameRay ℝ d (j.val - i.val) := by
  constructor
  · rintro ⟨ht, hu⟩
    obtain ⟨_, _, h⟩ := exists_incidentTriangle_at_vertex hT
    have hf : d ∈ frontier (vertexSector T i) := by
      rw [h.isClosed_vertexSector.frontier_eq]
      exact ⟨ht, fun hp => hne (eq_of_mem_interior_vertexSector hT hU hp hu)⟩
    obtain ⟨j, hij, hj, hr⟩ := (mem_frontier_vertexSector_iff_incident hT).mp hf
    exact ⟨j, hij, hj, (mem_vertexSector_iff_incident_of_sameRay hU hij hd hr).mp hu, hr⟩
  · rintro ⟨j, hj, ht, hu, hr⟩
    exact ⟨(mem_vertexSector_iff_incident_of_sameRay hT hj hd hr).mpr ht,
      (mem_vertexSector_iff_incident_of_sameRay hU hj hd hr).mpr hu⟩

theorem filter_vertexSector_eq_incidentTriangles (hj : D.graph.Adj i j)
    (hd : d ≠ 0) (hr : SameRay ℝ d (j.val - i.val)) :
    (vertexTriangles D i).filter (fun T => d ∈ vertexSector T i) = incidentTriangles D i j := by
  ext T
  rw [Finset.mem_filter]
  refine ⟨fun ⟨ht, hs⟩ => (mem_vertexSector_iff_incident_of_sameRay ht hj hd hr).mp hs,
    fun ht => ?_⟩
  obtain ⟨hT, hi, _⟩ := mem_incidentTriangles.mp ht
  have hv : T ∈ vertexTriangles D i := mem_vertexTriangles.mpr ⟨hT, hi⟩
  exact ⟨hv, (mem_vertexSector_iff_incident_of_sameRay hv hj hd hr).mpr ht⟩

theorem card_filter_vertexSector_of_sameRay (hj : D.graph.Adj i j)
    (hd : d ≠ 0) (hr : SameRay ℝ d (j.val - i.val)) :
    ((vertexTriangles D i).filter (fun T => d ∈ vertexSector T i)).card =
      if midpoint ℝ i.val j.val ∈ interior (convexHull ℝ (S : Set Pt)) then 2 else 1 := by
  rw [filter_vertexSector_eq_incidentTriangles hj hd hr,
    ← card_oppositeSites_eq_card_incidentTriangles D hj.ne]
  exact card_edgeOppositeSites D hj

theorem existsUnique_interior_vertexSector
    (hi : i.val ∈ interior (convexHull ℝ (S : Set Pt)))
    (hd : ∀ j, D.graph.Adj i j → ¬SameRay ℝ d (j.val - i.val)) :
    ∃! T, T ∈ vertexTriangles D i ∧ d ∈ interior (vertexSector T i) := by
  have hcov := Set.eq_univ_iff_forall.mp (iUnion_vertexSector_eq_univ D hi) d
  obtain ⟨T, hT, ht⟩ := Set.mem_iUnion₂.mp hcov
  have hp : d ∈ interior (vertexSector T i) := by
    by_contra hn
    have hf : d ∈ frontier (vertexSector T i) := ⟨subset_closure ht, hn⟩
    obtain ⟨j, hj, _, hr⟩ := (mem_frontier_vertexSector_iff_incident hT).mp hf
    exact hd j hj hr
  exact ⟨T, ⟨hT, hp⟩, fun _ hu =>
    eq_of_mem_interior_vertexSector hu.1 hT hu.2 ht⟩

end DelaunayDirect.GPMotion
