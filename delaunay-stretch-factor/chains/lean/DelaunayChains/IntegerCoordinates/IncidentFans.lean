import DelaunayChains.IntegerCoordinates.BoundaryFan

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {K : Set Pt} {p : Pt}

private theorem dense_compl_line (a b : Pt) : Dense (line[ℝ, a, b] : Set Pt)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  refine Set.not_nonempty_iff_eq_empty.mp fun hi => ?_
  have ht : line[ℝ, a, b] = ⊤ := by
    simpa using (line[ℝ, a, b]).convex.interior_nonempty_iff_affineSpan_eq_top.mp hi
  have h := (collinear_pair ℝ a b).finrank_le_one
  rw [← direction_affineSpan, ht, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin] at h
  exact absurd h (by decide)

theorem isPreconnected_punctured (hK : Convex ℝ K) (hi : (interior K).Nonempty) (p : Pt) :
    IsPreconnected (K \ {p}) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hd := (dense_compl_line x p).inter_of_isOpen_left (dense_compl_line y p)
    (line[ℝ, x, p]).isClosed_of_finiteDimensional.isOpen_compl
  obtain ⟨z, ⟨hzx, hzy⟩, hz⟩ := hd.exists_mem_open isOpen_interior hi
  have path (a : Pt) (ha : a ∈ K \ {p}) (hne : z ∉ line[ℝ, a, p]) :
      segment ℝ a z ⊆ K \ {p} := by
    intro w hw
    refine ⟨hK.segment_subset ha.1 (interior_subset hz) hw, ?_⟩
    rintro (rfl : w = p)
    exact hne ((mem_segment_iff_wbtw.mp hw).right_mem_affineSpan_of_left_ne ha.2)
  exact ⟨_, Set.union_subset (path x hx hzx) (path y hy hzy),
    .inl (left_mem_segment ..), .inr (left_mem_segment ..),
    (convex_segment ..).isPreconnected.union z (right_mem_segment ..)
      (right_mem_segment ..) (convex_segment ..).isPreconnected⟩

private theorem interior_inter_ball_nonempty (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hp : p ∈ K) {r : ℝ} (hr : 0 < r) : (interior (K ∩ Metric.ball p r)).Nonempty := by
  have hc : p ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hp
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hc r hr
  rw [interior_inter, Metric.isOpen_ball.interior_eq]
  exact ⟨z, hz, Metric.mem_ball.mpr ((dist_comm ..).trans_lt hd)⟩

private theorem closed_cover_induction {ι : Type*} {s : Finset ι} {F : ι → Set Pt}
    (hc : IsPreconnected K) (hF : ∀ i ∈ s, IsClosed (F i))
    (cover : ∀ z ∈ K, ∃ i ∈ s, z ∈ F i) (hit : ∀ i ∈ s, (K ∩ F i).Nonempty)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {P : ι → Prop} (base : P i)
    (step : ∀ a ∈ s, ∀ b ∈ s, ∀ z ∈ K, z ∈ F a → z ∈ F b → P a → P b) : P j := by
  let part (Q : ι → Prop) := ⋃ a ∈ s.filter Q, F a
  have closed (Q) : IsClosed (part Q) :=
    isClosed_biUnion_finset fun a ha => hF a (mem_filter.mp ha).1
  have mem (Q) (z) : z ∈ part Q ↔ ∃ a ∈ s, Q a ∧ z ∈ F a := by
    simp only [part, Set.mem_iUnion, mem_filter, exists_prop, and_assoc]
  have hcov : K ⊆ part P ∪ part (fun a => ¬ P a) := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := cover z hz
    by_cases h : P a
    · exact .inl ((mem _ _).mpr ⟨a, ha, h, hza⟩)
    exact .inr ((mem _ _).mpr ⟨a, ha, h, hza⟩)
  by_contra hn
  obtain ⟨x, hx, hxi⟩ := hit i hi
  obtain ⟨y, hy, hyj⟩ := hit j hj
  obtain ⟨z, hz, hu, hv⟩ := isPreconnected_closed_iff.mp hc _ _ (closed P) (closed _) hcov
    ⟨x, hx, (mem _ _).mpr ⟨i, hi, base, hxi⟩⟩
    ⟨y, hy, (mem _ _).mpr ⟨j, hj, hn, hyj⟩⟩
  obtain ⟨a, ha, hpa, hza⟩ := (mem _ _).mp hu
  obtain ⟨b, hb, hnb, hzb⟩ := (mem _ _).mp hv
  exact hnb (step a ha b hb z hz hza hzb hpa)

variable {X : Finset Pt} (DX : DelaunayTriangulation X) {u : X}

theorem incidentFaces_near (u : X) :
    ∃ r > 0, ∀ z ∈ convexHull ℝ (X : Set Pt) ∩ Metric.ball u.val r,
      ∃ T ∈ incidentFaces DX u.val, z ∈ T.region := by
  let A := ⋃ T ∈ DX.triangles \ incidentFaces DX u.val, T.region
  have ha : IsClosed A := isClosed_biUnion_finset fun T _ => T.isClosed_region
  have hu : u.val ∈ Aᶜ := by
    intro h
    obtain ⟨T, ht, hz⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
    have he : EmptyTriple X T := ⟨DX.vertices_subset T ht, DX.empty_disk T ht⟩
    exact hn ((mem_incidentFaces DX).mpr ⟨ht, he.vertex_of_mem u.property hz⟩)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ha.isOpen_compl _ hu
  refine ⟨r, hr, fun z hz => ?_⟩
  obtain ⟨T, ht, hzt⟩ := DX.cover z hz.1
  refine ⟨T, ?_, hzt⟩
  by_contra hn
  exact hsub hz.2 (Set.mem_iUnion₂.mpr ⟨T, mem_sdiff.mpr ⟨ht, hn⟩, hzt⟩)

theorem incidentFaces_induction {T U : Triangle} (ht : T ∈ incidentFaces DX u.val)
    (hu : U ∈ incidentFaces DX u.val) {P : Triangle → Prop} (base : P T)
    (step : ∀ A ∈ incidentFaces DX u.val, ∀ B ∈ incidentFaces DX u.val,
      ∀ v : X, u ≠ v → v.val ∈ A.vertices → v.val ∈ B.vertices → P A → P B) : P U := by
  obtain ⟨r, hr, hnear⟩ := incidentFaces_near DX u
  have hc := convex_convexHull ℝ (X : Set Pt)
  have hi := interior_inter_ball_nonempty hc (hull_interior_nonempty DX)
    (subset_convexHull ℝ _ u.property) hr
  refine closed_cover_induction (F := Triangle.region)
    (isPreconnected_punctured (hc.inter (convex_ball _ _)) hi u.val)
    (fun A _ => A.isClosed_region) (fun z hz => hnear z hz.1) ?_ ht hu base ?_
  · intro A ha
    obtain ⟨ha, hv⟩ := (mem_incidentFaces DX).mp ha
    have hi' := interior_inter_ball_nonempty (convex_convexHull ℝ _) (region_interior_nonempty A)
      (A.vertex_mem_region hv) hr
    obtain ⟨z, hn, hz⟩ := (dense_compl_singleton u.val).exists_mem_open isOpen_interior hi'
    obtain ⟨hza, hzr⟩ := interior_subset hz
    exact ⟨z, ⟨⟨convexHull_mono (coe_subset.mpr (DX.vertices_subset A ha)) hza, hzr⟩, hn⟩, hza⟩
  intro A ha B hb z hz hza hzb hpa
  have h : z ∈ A.region ∩ B.region := ⟨hza, hzb⟩
  have ha' := ((mem_incidentFaces DX).mp ha).1
  rw [DX.common_face A ha' B ((mem_incidentFaces DX).mp hb).1] at h
  have hn : ¬ (A.vertices : Set Pt) ∩ B.vertices ⊆ {u.val} :=
    fun hs => hz.2 (convexHull_min hs (convex_singleton u.val) h)
  obtain ⟨w, ⟨hwa, hwb⟩, hne⟩ := Set.not_subset.mp hn
  exact step A ha B hb ⟨w, DX.vertices_subset A ha' hwa⟩
    (fun he => hne (congrArg Subtype.val he.symm)) hwa hwb hpa

include DX in
theorem boundaryEdges_induction {e e' : Sym2 X} (he : e ∈ boundaryEdges X)
    (he' : e' ∈ boundaryEdges X) {P : Sym2 X → Prop} (base : P e)
    (step : ∀ a ∈ boundaryEdges X, ∀ b ∈ boundaryEdges X,
      ∀ v : X, v ∈ a → v ∈ b → P a → P b) : P e' := by
  obtain ⟨c, hc⟩ := hull_interior_nonempty DX
  have hK := convex_convexHull ℝ (X : Set Pt)
  refine closed_cover_induction (F := fanRegion c)
    (isPreconnected_punctured hK ⟨c, hc⟩ c) ?_
    (fun z hz => fanRegion_cover DX hc z hz.1) ?_ he he' base ?_
  · intro a ha
    obtain ⟨T, ht, _⟩ := fanRegion_triangle hc ha
    rw [← ht]
    exact T.isClosed_region
  · intro a ha
    obtain ⟨v, hv⟩ := a.toFinset_nonempty
    have hm := (site_mem_boundaryEdge_iff ha).mpr (Sym2.mem_toFinset.mp hv)
    have hf := boundaryEdge_subset_frontier ha hm
    exact ⟨v.val, ⟨subset_convexHull ℝ _ v.property, fun h => hf.2 ((show v.val = c from h) ▸ hc)⟩,
      mem_fanRegion.mpr ⟨v.val, hm, right_mem_segment ..⟩⟩
  intro a ha b hb z hz hza hzb hpa
  by_cases heq : a = b
  · exact heq ▸ hpa
  obtain ⟨x, hx, hzx⟩ := mem_fanRegion.mp hza
  obtain ⟨y, hy, hzy⟩ := mem_fanRegion.mp hzb
  have hr := existsUnique_frontier_ray hK (X.finite_toSet.isCompact_convexHull ℝ) hc
    (sub_ne_zero.mpr (show z ≠ c from hz.2))
  have hxy : x = y := hr.unique
    ⟨boundaryEdge_subset_frontier ha hx, (mem_segment_iff_wbtw.mp hzx).sameRay_vsub_left⟩
    ⟨boundaryEdge_subset_frontier hb hy, (mem_segment_iff_wbtw.mp hzy).sameRay_vsub_left⟩
  obtain ⟨v, hva, hvb, _⟩ := boundaryEdges_inter DX ha hb heq ⟨hx, hxy.symm ▸ hy⟩
  exact step a ha b hb v hva hvb hpa

end DelaunayChains.IntegerCoordinates
