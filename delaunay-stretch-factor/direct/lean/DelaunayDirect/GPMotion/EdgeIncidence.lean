module

public import DelaunayDirect.GPMotion.OptionalDiagonal
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter Topology

variable {S : Finset Pt} {D : DelaunayTriangulation S} {u v : S}
    {T U : Triangle} {b d z : Pt}

theorem circumdisk_eq_of_trianglePlane_eq (hp : trianglePlane T = trianglePlane U) :
    T.circumdisk = U.circumdisk := by
  have hc : T.circumdisk.center = U.circumdisk.center := congrArg LiftPlane.c hp
  have hr : T.circumdisk.radius = U.circumdisk.radius := by
    have ha := congrArg LiftPlane.a hp
    simp only [trianglePlane, LiftPlane.radial, hc, sub_left_inj] at ha
    exact (sq_eq_sq₀ T.circumdisk.radius_pos.le U.circumdisk.radius_pos.le).mp ha
  generalize T.circumdisk = O, U.circumdisk = P at hc hr ⊢
  cases O
  cases P
  rw [Disk.mk.injEq]
  exact ⟨hc, hr⟩

theorem triangle_eq_of_vertices_eq (he : T.vertices = U.vertices) : T = U := by
  have hp : trianglePlane T = trianglePlane U := by
    apply LiftPlane.eq_trianglePlane_of_vertices_subset (S := T.vertices)
    rw [← he]
    exact vertices_subset_trianglePlane_contacts (Set.Subset.refl _)
  have hd := circumdisk_eq_of_trianglePlane_eq hp
  cases T
  cases U
  rw [Triangle.mk.injEq]
  exact ⟨he, hd⟩

def incidentTriangles (D : DelaunayTriangulation S) (u v : S) : Finset Triangle :=
  (D.triangles.finite_toSet.sep fun T => u.val ∈ T.vertices ∧ v.val ∈ T.vertices).toFinset

@[simp] theorem mem_incidentTriangles :
    T ∈ incidentTriangles D u v ↔ T ∈ D.triangles ∧ u.val ∈ T.vertices ∧ v.val ∈ T.vertices :=
  Set.Finite.mem_toFinset _

structure IncidentTriangle (D : DelaunayTriangulation S) (u v : S) (T : Triangle) (b : Pt) : Prop where
  mem : T ∈ D.triangles
  vertices : (T.vertices : Set Pt) = {b, u.val, v.val}

theorem exists_incidentTriangle (hne : u ≠ v) (ht : T ∈ incidentTriangles D u v) :
    ∃ b, IncidentTriangle D u v T b := by
  obtain ⟨hT, hu, hv⟩ := mem_incidentTriangles.mp ht
  have hsub : ({u.val, v.val} : Set Pt) ⊆ T.vertices := Set.pair_subset hu hv
  have hcard : (T.vertices : Set Pt).ncard = 3 := by rw [Set.ncard_coe_finset, T.card_vertices]
  have hpair := Set.ncard_pair (Subtype.val_injective.ne hne)
  have hlt : ({u.val, v.val} : Set Pt).ncard < (T.vertices : Set Pt).ncard := by
    rw [hpair, hcard]
    decide
  obtain ⟨b, hb, hout⟩ := Set.exists_of_ssubset ⟨hsub, fun h => hlt.not_ge (Set.ncard_le_ncard h)⟩
  refine ⟨b, hT, (Set.eq_of_subset_of_ncard_le (Set.insert_subset hb hsub) ?_).symm⟩
  rw [hcard, Set.ncard_insert_of_notMem hout, hpair]

namespace IncidentTriangle

variable (h : IncidentTriangle D u v T b)

include h

theorem left : u.val ∈ T.vertices := h.vertices.symm.subset (by simp)
theorem right : v.val ∈ T.vertices := h.vertices.symm.subset (by simp)
theorem third : b ∈ T.vertices := h.vertices.symm.subset (by simp)

theorem noncollinear : ¬Collinear ℝ ({b, u.val, v.val} : Set Pt) :=
  h.vertices ▸ T.noncollinear

theorem ne : u ≠ v :=
  fun he => ne₂₃_of_not_collinear h.noncollinear (congrArg Subtype.val he)

theorem incident : T ∈ incidentTriangles D u v :=
  mem_incidentTriangles.mpr ⟨h.mem, h.left, h.right⟩

def basis : AffineBasis (Fin 3) ℝ Pt := by
  have hi := affineIndependent_iff_not_collinear_set.mpr h.noncollinear
  exact ⟨![b, u.val, v.val], hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩

theorem range_basis : Set.range h.basis = (T.vertices : Set Pt) := by
  change Set.range ![b, u.val, v.val] = _
  simp only [h.vertices, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]

theorem mem_region_iff : z ∈ T.region ↔ ∀ i, 0 ≤ h.basis.coord i z := by
  rw [Triangle.region, ← h.range_basis, h.basis.convexHull_eq_nonneg_coord]
  rfl

theorem coord_midpoint (i : Fin 3) :
    h.basis.coord i (midpoint ℝ u.val v.val) = if i = 0 then 0 else (2 : ℝ)⁻¹ := by
  change h.basis.coord i (midpoint ℝ (h.basis 1) (h.basis 2)) = _
  rw [AffineMap.map_midpoint, h.basis.coord_apply, h.basis.coord_apply, midpoint_eq_smul_add,
    smul_eq_mul, invOf_eq_inv]
  fin_cases i <;> norm_num

theorem vertex_mem_of_coord_ne_zero (hU : U ∈ D.triangles) (ht : z ∈ T.region) (hu : z ∈ U.region)
    {i : Fin 3} (hi : h.basis.coord i z ≠ 0) : h.basis i ∈ U.vertices := by
  by_contra hn
  have he : Set.EqOn (h.basis.coord i) (AffineMap.const ℝ Pt (0 : ℝ))
      ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt)) := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨j, rfl⟩ := h.range_basis.symm.subset hx
    exact h.basis.coord_apply_ne (fun e => hn (e.symm ▸ hx'))
  have hz := (D.common_face T h.mem U hU).subset ⟨ht, hu⟩
  exact hi (AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hz))

theorem midpoint_mem : midpoint ℝ u.val v.val ∈ T.region :=
  (convex_convexHull ℝ _).midpoint_mem (T.vertex_mem_region h.left) (T.vertex_mem_region h.right)

theorem incident_of_midpoint_mem (hU : U ∈ D.triangles) (hu : midpoint ℝ u.val v.val ∈ U.region) :
    U ∈ incidentTriangles D u v := by
  refine mem_incidentTriangles.mpr ⟨hU, h.vertex_mem_of_coord_ne_zero hU h.midpoint_mem hu
    (i := 1) ?_, h.vertex_mem_of_coord_ne_zero hU h.midpoint_mem hu (i := 2) ?_⟩ <;>
    norm_num [h.coord_midpoint]

theorem eventually_mem_region_iff :
    ∀ᶠ z in 𝓝 (midpoint ℝ u.val v.val), z ∈ T.region ↔ 0 ≤ h.basis.coord 0 z := by
  have hp : ∀ᶠ z in 𝓝 (midpoint ℝ u.val v.val), ∀ i : Fin 3, i ≠ 0 → 0 < h.basis.coord i z := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    have pos : 0 < h.basis.coord i (midpoint ℝ u.val v.val) := by
      rw [h.coord_midpoint, ite_eq_right hi]
      norm_num
    exact ((continuous_barycentric_coord h.basis i).continuousAt.eventually
      (lt_mem_nhds pos)).mono fun _ hz _ => hz
  filter_upwards [hp] with z hz
  rw [h.mem_region_iff]
  exact ⟨fun hc => hc 0, fun hc i => (eq_or_ne i 0).elim (fun e => e.symm ▸ hc)
    (fun hi => (hz i hi).le)⟩

theorem coord_eq_zero_iff : h.basis.coord 0 z = 0 ↔ z ∈ line[ℝ, u.val, v.val] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro hz
    have hs := h.basis.sum_coord_apply_eq_one z
    have he := h.basis.linear_combination_coord_eq_self z
    rw [Fin.sum_univ_three, hz, zero_add] at hs
    rw [Fin.sum_univ_three, hz, zero_smul, zero_add] at he
    refine ⟨h.basis.coord 2 z, ?_⟩
    rw [AffineMap.lineMap_apply_module, ← eq_sub_of_add_eq hs]
    exact he
  · rintro ⟨t, rfl⟩
    change h.basis.coord 0 (AffineMap.lineMap (h.basis 1) (h.basis 2) t) = 0
    rw [AffineMap.apply_lineMap, h.basis.coord_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      h.basis.coord_apply_ne (by decide : (0 : Fin 3) ≠ 2), AffineMap.lineMap_same]
    rfl

theorem coord_lineMap (z : Pt) (t : ℝ) :
    h.basis.coord 0 (AffineMap.lineMap (midpoint ℝ u.val v.val) z t) = t * h.basis.coord 0 z := by
  rw [AffineMap.apply_lineMap, h.coord_midpoint, ite_eq_left rfl, AffineMap.lineMap_apply_ring, mul_zero,
    zero_add]

theorem coord_third : h.basis.coord 0 b = 1 := h.basis.coord_apply_eq 0

theorem coord_neg_of_ne (k : IncidentTriangle D u v U d) (hne : T ≠ U) :
    h.basis.coord 0 d < 0 := by
  by_contra! hle
  have ht := AffineMap.lineMap_continuous.tendsto' _ _
    (AffineMap.lineMap_apply_zero (k := ℝ) (midpoint ℝ u.val v.val) d)
  obtain ⟨t, ht0, hiff, ht1⟩ :=
    ((ht.eventually h.eventually_mem_region_iff).and (eventually_lt_nhds zero_lt_one)).exists_gt
  have hT := hiff.mpr (by rw [h.coord_lineMap]; exact mul_nonneg ht0.le hle)
  have hU := (convex_convexHull ℝ _).segment_subset k.midpoint_mem (U.vertex_mem_region k.third)
    (lineMap_mem_segment ℝ _ _ ⟨ht0.le, ht1.le⟩)
  have hd : d ∈ T.vertices := k.vertex_mem_of_coord_ne_zero h.mem hU hT (i := 0)
    (by rw [k.coord_lineMap, k.coord_third, mul_one]; exact ht0.ne')
  apply hne
  apply triangle_eq_of_vertices_eq
  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [U.card_vertices, T.card_vertices])).symm
  rw [← Finset.coe_subset, k.vertices]
  exact Set.insert_subset hd (Set.pair_subset h.left h.right)

theorem sOppSide_of_coord_neg (hd : h.basis.coord 0 d < 0) :
    (line[ℝ, u.val, v.val]).SOppSide b d := by
  have hb : 0 < h.basis.coord 0 b := h.coord_third.symm ▸ zero_lt_one
  have cut : (0 : ℝ) ∈ h.basis.coord 0 '' openSegment ℝ d b := by
    rw [image_openSegment]
    exact Ioo_subset_openSegment ⟨hd, hb⟩
  obtain ⟨x, hx, he⟩ := cut
  have hw := mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hx)
  exact ⟨hw.symm.wOppSide₁₃ (h.coord_eq_zero_iff.mp he), mt h.coord_eq_zero_iff.mpr hb.ne',
    mt h.coord_eq_zero_iff.mpr hd.ne⟩

theorem sOppSide_of_ne (k : IncidentTriangle D u v U d) (hne : T ≠ U) :
    (line[ℝ, u.val, v.val]).SOppSide b d :=
  h.sOppSide_of_coord_neg (h.coord_neg_of_ne k hne)

theorem incidentTriangles_eq_pair (k : IncidentTriangle D u v U d) (hne : T ≠ U) :
    (incidentTriangles D u v : Set Triangle) = {T, U} := by
  refine Set.Subset.antisymm ?_ (Set.pair_subset h.incident k.incident)
  intro V hV
  by_contra hout
  have htv : T ≠ V := fun he => hout (by simp [he])
  have huv : U ≠ V := fun he => hout (by simp [he])
  obtain ⟨e, l⟩ := exists_incidentTriangle h.ne hV
  exact ((h.sOppSide_of_ne k hne).trans (k.sOppSide_of_ne l huv)).not_sOppSide
    (h.sOppSide_of_ne l htv)

theorem midpoint_mem_interior_union (k : IncidentTriangle D u v U d) (hne : T ≠ U) :
    midpoint ℝ u.val v.val ∈ interior (T.region ∪ U.region) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h.eventually_mem_region_iff, k.eventually_mem_region_iff] with z ht hu
  rw [Set.mem_union, ht, hu]
  by_contra! hout
  have hb := h.sOppSide_of_coord_neg hout.1
  have hd := k.sOppSide_of_coord_neg hout.2
  exact (hb.trans hd.symm).not_sOppSide (h.sOppSide_of_ne k hne)

theorem eventually_incident :
    ∀ᶠ z in 𝓝 (midpoint ℝ u.val v.val),
      ∀ U ∈ D.triangles, z ∈ U.region → U ∈ incidentTriangles D u v := by
  refine (eventually_all_finset D.triangles).mpr fun U hU => ?_
  by_cases hm : midpoint ℝ u.val v.val ∈ U.region
  · exact Eventually.of_forall fun _ _ => h.incident_of_midpoint_mem hU hm
  filter_upwards [U.isClosed_region.isOpen_compl.mem_nhds hm] with z hz
  exact fun hu => (hz hu).elim

theorem exists_other (hm : midpoint ℝ u.val v.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∃ U ∈ incidentTriangles D u v, T ≠ U := by
  have hl := AffineMap.lineMap_continuous.tendsto' _ _
    (AffineMap.lineMap_apply_zero (k := ℝ) (midpoint ℝ u.val v.val) b)
  obtain ⟨t, ht, hq, hall⟩ := ((hl.eventually_mem (mem_interior_iff_mem_nhds.mp hm)).and
    (hl.eventually h.eventually_incident)).exists_lt
  obtain ⟨U, hU, hz⟩ := D.cover _ hq
  refine ⟨U, hall U hU hz, ?_⟩
  rintro rfl
  have hi := h.mem_region_iff.mp hz 0
  rw [h.coord_lineMap, h.coord_third, mul_one] at hi
  exact ht.not_ge hi

end IncidentTriangle

theorem exists_incidentTriangle_of_adj (D : DelaunayTriangulation S) (h : D.graph.Adj u v) :
    ∃ T b, IncidentTriangle D u v T b := by
  obtain ⟨hne, T, hT, hu, hv⟩ := h
  exact ⟨T, exists_incidentTriangle hne (mem_incidentTriangles.mpr ⟨hT, hu, hv⟩)⟩

theorem exists_two_incidentTriangles (D : DelaunayTriangulation S) (h : D.graph.Adj u v)
    (hm : midpoint ℝ u.val v.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∃ T U b d, IncidentTriangle D u v T b ∧ IncidentTriangle D u v U d ∧ T ≠ U ∧
      (incidentTriangles D u v : Set Triangle) = {T, U} ∧ (line[ℝ, u.val, v.val]).SOppSide b d := by
  obtain ⟨T, b, ht⟩ := exists_incidentTriangle_of_adj D h
  obtain ⟨U, hU, hne⟩ := ht.exists_other hm
  obtain ⟨d, hu⟩ := exists_incidentTriangle h.ne hU
  exact ⟨T, U, b, d, ht, hu, hne, ht.incidentTriangles_eq_pair hu hne, ht.sOppSide_of_ne hu hne⟩

theorem card_incidentTriangles_eq_two (D : DelaunayTriangulation S) (h : D.graph.Adj u v)
    (hm : midpoint ℝ u.val v.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    (incidentTriangles D u v).card = 2 := by
  obtain ⟨T, U, _, _, _, _, hne, he, _⟩ := exists_two_incidentTriangles D h hm
  rw [← Set.ncard_coe_finset, he, Set.ncard_pair hne]

theorem card_incidentTriangles_eq_one (D : DelaunayTriangulation S) (h : D.graph.Adj u v)
    (hm : midpoint ℝ u.val v.val ∉ interior (convexHull ℝ (S : Set Pt))) :
    (incidentTriangles D u v).card = 1 := by
  obtain ⟨T, b, ht⟩ := exists_incidentTriangle_of_adj D h
  refine Finset.card_eq_one.mpr ⟨T, ?_⟩
  ext U
  rw [Finset.mem_singleton]
  refine ⟨fun hU => ?_, fun he => he.symm ▸ ht.incident⟩
  obtain ⟨d, hu⟩ := exists_incidentTriangle h.ne hU
  by_contra hne
  have hs : T.region ∪ U.region ⊆ convexHull ℝ (S : Set Pt) :=
    Set.union_subset (convexHull_mono (D.vertices_subset T ht.mem))
      (convexHull_mono (D.vertices_subset U hu.mem))
  exact hm (interior_mono hs (ht.midpoint_mem_interior_union hu (Ne.symm hne)))

theorem exists_two_incidentTriangles_of_optionalGraph_adj (D : DelaunayTriangulation S)
    (h : (optionalGraph D).Adj u v) :
    ∃ T U b d, IncidentTriangle D u v T b ∧ IncidentTriangle D u v U d ∧ T ≠ U ∧
      (incidentTriangles D u v : Set Triangle) = {T, U} ∧ (line[ℝ, u.val, v.val]).SOppSide b d ∧
      trianglePlane T = trianglePlane U ∧
      (openSegment ℝ u.val v.val ∩ openSegment ℝ b d).Nonempty := by
  have hm := openSegment_subset_interior_of_optionalGraph_adj D h (midpoint_mem_openSegment _ _)
  obtain ⟨T, U, b, d, ht, hu, hne, he, hop⟩ :=
    exists_two_incidentTriangles D (optionalGraph_adj_iff.mp h).1 hm
  have hp := trianglePlane_eq_of_optionalGraph_adj D h ht.mem ht.left ht.right
    hu.mem hu.left hu.right
  have hd := isDiagonal_of_incident_triangle D h ht.mem ht.left ht.right
  refine ⟨T, U, b, d, ht, hu, hne, he, hop, hp,
    LiftPlane.crossing_of_sOppSide hd.polygon.1 hd.left hd.right hd.ne ?_ ?_ hop⟩
  · exact (triangle_support D ht.mem).2 ht.third
  · rw [hp]
    exact (triangle_support D hu.mem).2 hu.third

end DelaunayDirect.GPMotion
