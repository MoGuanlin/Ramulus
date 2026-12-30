module

public import DelaunayDirect.GPMotion.BoundaryEdges
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Module

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry
open scoped Classical Real CoordinatePlane

variable {S : Finset Pt} {D : DelaunayTriangulation S} {p q : S × S} {i : S} {z m : Pt}

theorem boundarySites_nonempty (hS : S.Nonempty) : (boundarySites S).Nonempty := by
  by_contra hn
  have hs : (S : Set Pt) ⊆ interior (convexHull ℝ (S : Set Pt)) :=
    fun x hx => by_contra fun hi => hn ⟨⟨x, hx⟩, mem_boundarySites.mpr hi⟩
  have hc := S.finite_toSet.isCompact_convexHull ℝ
  have ho := subset_interior_iff_isOpen.mp (convexHull_min hs (convex_convexHull ℝ _).interior)
  exact hc.ne_univ (IsClopen.eq_univ ⟨hc.isClosed, ho⟩ (convexHull_nonempty_iff.mpr hS.to_set))

theorem orientedBoundaryEdges_nonempty (D : DelaunayTriangulation S) :
    (orientedBoundaryEdges D).Nonempty := by
  obtain ⟨T, hT⟩ := D.nonempty
  obtain ⟨i, _, _, _⟩ := exists_incidentTriangle_of_mem hT
  rw [← Finset.card_pos, card_orientedBoundaryEdges, Finset.card_pos]
  exact boundarySites_nonempty ⟨_, i.property⟩

theorem centralAngle_sign (hp : p ∈ orientedBoundaryEdges D)
    (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) :
    (∡ p.1.val z p.2.val).sign = 1 :=
  (oangle_rotate_sign p.2.val p.1.val z).trans
    (oangle_sign_of_boundaryRay_interior (mem_orientedBoundaryEdges.mp hp) hz)

theorem mem_openSegment_of_boundary_signs (hp : p ∈ orientedBoundaryEdges D)
    (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) (hm : m ∈ convexHull ℝ (S : Set Pt))
    (hn : m ∉ interior (convexHull ℝ (S : Set Pt)))
    (hl : (∡ p.1.val z m).sign = 1) (hr : (∡ m z p.2.val).sign = 1) :
    m ∈ openSegment ℝ p.1.val p.2.val := by
  have hs := centralAngle_sign hp hz
  have hnc := mt oangle_sign_eq_zero_iff_collinear.mpr (hs.trans_ne one_ne_zero)
  rw [Set.insert_comm] at hnc
  have hi := affineIndependent_iff_not_collinear_set.mpr hnc
  let B : AffineBasis (Fin 3) ℝ Pt :=
    ⟨![z, p.1.val, p.2.val], hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩
  have hsum := B.sum_coord_apply_eq_one m
  have he := B.linear_combination_coord_eq_self m
  rw [Fin.sum_univ_three] at hsum he
  change _ • z + _ • p.1.val + _ • p.2.val = m at he
  have hd : m - z = B.coord 1 m • (p.1.val - z) + B.coord 2 m • (p.2.val - z) := by
    rw [add_assoc] at hsum
    rw [eq_sub_of_add_eq hsum] at he
    exact sub_eq_iff_eq_add.mpr (he.symm.trans (by module))
  change (o.oangle (p.1.val - z) (p.2.val - z)).sign = 1 at hs
  change (o.oangle (p.1.val - z) (m - z)).sign = 1 at hl
  change (o.oangle (m - z) (p.2.val - z)).sign = 1 at hr
  rw [hd, o.oangle_sign_smul_add_smul_right, hs, mul_one, sign_eq_one_iff] at hl
  rw [hd, o.oangle_sign_smul_add_smul_left, hs, mul_one, sign_eq_one_iff] at hr
  have hzero : B.coord 0 m = 0 := by
    have hd' : m - p.1.val = B.coord 2 m • (p.2.val - p.1.val) + B.coord 0 m • (z - p.1.val) := by
      rw [add_comm (B.coord 0 m), add_assoc] at hsum
      rw [eq_sub_of_add_eq hsum] at he
      exact sub_eq_iff_eq_add.mpr (he.symm.trans (by module))
    have hu := mem_orientedBoundaryEdges.mp hp
    have hsign : (∡ p.2.val p.1.val m).sign = SignType.sign (B.coord 0 m) := by
      change (o.oangle (p.2.val - p.1.val) (m - p.1.val)).sign = _
      rw [hd', o.oangle_sign_smul_add_smul_right]
      change _ * (∡ p.2.val p.1.val z).sign = _
      rw [oangle_sign_of_boundaryRay_interior hu hz, mul_one]
    have h := oangle_sign_of_mem_boundaryRays hu hm
    rw [hsign, sign_eq_zero_iff, sign_eq_one_iff] at h
    refine h.resolve_right fun hpos => hn ?_
    have hsub : Set.range B ⊆ convexHull ℝ (S : Set Pt) := by
      change Set.range ![z, p.1.val, p.2.val] ⊆ _
      simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
      exact Set.insert_subset (interior_subset hz) (Set.pair_subset
        (subset_convexHull ℝ _ p.1.property) (subset_convexHull ℝ _ p.2.property))
    apply interior_mono (convexHull_min hsub (convex_convexHull ℝ _))
    rw [B.interior_convexHull, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨hpos, hr, hl⟩
  rw [hzero, zero_add] at hsum
  rw [hzero, zero_smul, zero_add] at he
  exact ⟨_, _, hr, hl, hsum, he⟩

theorem eq_of_midpoint_mem_boundaryEdge (hp : p ∈ orientedBoundaryEdges D)
    (hq : q ∈ orientedBoundaryEdges D)
    (hm : midpoint ℝ q.1.val q.2.val ∈ segment ℝ p.1.val p.2.val) : p = q := by
  obtain ⟨_, ht⟩ := exactTie_of_adj Subtype.val_injective
    (forcedGraph_adj_of_mem_boundaryRays (mem_orientedBoundaryEdges.mp hp))
  obtain ⟨_, hu⟩ := exactTie_of_adj Subtype.val_injective
    (forcedGraph_adj_of_mem_boundaryRays (mem_orientedBoundaryEdges.mp hq))
  rw [← convexHull_pair] at hm
  have he := LiftPlane.inter_contacts_eq_pair_of_midpoint ht.two_contacts.1 hu.two_contacts.1
    ht.two_contacts.2.symm.subset (Subtype.val_injective.ne hu.ne) hu.two_contacts.2 hm
  obtain ⟨ha, hb⟩ := Set.pair_subset_iff.mp he.symm.subset
  apply (bijOn_mk_orientedBoundaryEdges D).injOn hp hq
  apply Sym2.map.injective Subtype.val_injective
  exact (Sym2.mem_and_mem_iff (Subtype.val_injective.ne hu.ne)).mp
    ⟨Sym2.mem_iff.mpr ha.1, Sym2.mem_iff.mpr hb.1⟩

theorem boundary_cut_ne_pi (hq : q ∈ orientedBoundaryEdges D) (hi : i ∈ boundarySites S)
    (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) :
    o.oangle (-(midpoint ℝ q.1.val q.2.val - z)) (i.val - z) ≠ π := by
  let m := midpoint ℝ q.1.val q.2.val
  have hj := mem_orientedBoundaryEdges.mp hq
  have hn := (mem_boundaryRays.mp hj).2
  have hne : m ≠ i.val := fun he => site_notMem_openSegment_of_adj D
    (adj_of_mem_boundaryRays hj) i.property (he ▸ midpoint_mem_openSegment _ _)
  intro he
  have hr : SameRay ℝ (m - z) (i.val - z) :=
    sameRay_neg_iff.mp (o.oangle_eq_pi_iff_sameRay_neg.mp he).2.2
  have hc := convex_convexHull ℝ (S : Set Pt)
  have hm := hc.midpoint_mem (subset_convexHull ℝ _ q.1.property)
    (subset_convexHull ℝ _ q.2.property)
  rcases wbtw_total_of_sameRay_vsub_left (x := z) (y := m) (z := i.val) hr with h | h
  · exact hn (hc.openSegment_interior_self_subset_interior hz (subset_convexHull ℝ _ i.property)
      (mem_openSegment_of_ne_left_right (ne_of_mem_of_not_mem hz hn) hne.symm h.mem_segment))
  · exact mem_boundarySites.mp hi (hc.openSegment_interior_self_subset_interior hz hm
      (mem_openSegment_of_ne_left_right (ne_of_mem_of_not_mem hz (mem_boundarySites.mp hi))
        hne h.mem_segment))

theorem centralAngle_eq_sub_fanArg (hp : p ∈ orientedBoundaryEdges D)
    (hq : q ∈ orientedBoundaryEdges D) (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) :
    let r := -(midpoint ℝ q.1.val q.2.val - z)
    ∠ p.1.val z p.2.val = fanArg r (p.2.val - z) - fanArg r (p.1.val - z) +
      if p = q then 2 * π else 0 := by
  let m := midpoint ℝ q.1.val q.2.val
  have hj := mem_orientedBoundaryEdges.mp hq
  have hn := (mem_boundaryRays.mp hj).2
  have hr : -(m - z) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hn).symm)
  have ha := boundary_cut_ne_pi hq ((bijOn_fst_orientedBoundaryEdges D).mapsTo hp) hz
  change InnerProductGeometry.angle (p.1.val - z) (p.2.val - z) = _
  rw [angle_eq_sub_fanArg (y := p.2.val - z) hr ha (centralAngle_sign hp hz)]
  have hcut : ((o.oangle (-(m - z)) (p.1.val - z)).sign = 1 ∧
      (o.oangle (-(m - z)) (p.2.val - z)).sign = -1) ↔ p = q := by
    rw [o.oangle_sign_neg_left, o.oangle_sign_neg_left, o.oangle_rev (p.1.val - z),
      Real.Angle.sign_neg, neg_neg, neg_inj]
    constructor
    · rintro ⟨hl, hu⟩
      have hm := (convex_convexHull ℝ (S : Set Pt)).midpoint_mem
        (subset_convexHull ℝ _ q.1.property) (subset_convexHull ℝ _ q.2.property)
      exact eq_of_midpoint_mem_boundaryEdge hp hq (openSegment_subset_segment _ _ _
        (mem_openSegment_of_boundary_signs hp hz hm hn hl hu))
    · rintro rfl
      have ht := sbtw_midpoint_of_ne ℝ (Subtype.val_injective.ne (adj_of_mem_boundaryRays hj).ne)
      exact ⟨(ht.oangle_sign_eq_left z).trans (centralAngle_sign hp hz),
        (ht.oangle_sign_eq_right z).trans (centralAngle_sign hp hz)⟩
  exact congrArg (_ + ·) (if_congr hcut rfl rfl)

theorem sum_centralAngles (D : DelaunayTriangulation S)
    (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∑ p ∈ orientedBoundaryEdges D, ∠ p.1.val z p.2.val = 2 * π := by
  obtain ⟨q, hq⟩ := orientedBoundaryEdges_nonempty D
  let f (i : S) := fanArg (-(midpoint ℝ q.1.val q.2.val - z)) (i.val - z)
  calc
    _ = ∑ p ∈ orientedBoundaryEdges D, (f p.2 - f p.1 + if p = q then 2 * π else 0) :=
      Finset.sum_congr rfl fun _ hp => centralAngle_eq_sub_fanArg hp hq hz
    _ = 2 * π := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_orientedBoundaryEdges_snd,
        sum_orientedBoundaryEdges_fst, sub_self, zero_add, Finset.sum_ite_eq', ite_eq_left hq]

theorem sum_boundaryAngles (D : DelaunayTriangulation S) :
    ∑ i ∈ boundarySites S, vertexAngleSum D i Subtype.val =
      ((boundarySites S).card - 2 : ℝ) * π := by
  obtain ⟨z, hz⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_eq_top_iff_not_collinear.mpr D.noncollinear)
  rw [sub_mul, eq_sub_iff_add_eq, ← sum_centralAngles D hz]
  exact sum_boundaryAngles_add_sum_centralAngles D hz

end DelaunayDirect.GPMotion
