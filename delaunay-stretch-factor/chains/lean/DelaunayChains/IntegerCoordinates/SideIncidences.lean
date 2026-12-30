import DelaunayChains.IntegerCoordinates.HullSides

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {S : Finset Pt} {u v w : S} {e : Sym2 S} {p : Pt} {H : Set Pt}

noncomputable def sideOfEdge : Sym2 S → Set Pt :=
  Sym2.lift ⟨fun a b => convexHull ℝ (S : Set Pt) ∩ (line[ℝ, a.val, b.val] : Set Pt),
    by intro a b; dsimp only; rw [AffineSubspace.affineSpan_pair_comm]⟩

theorem sideOfEdge_mk : sideOfEdge s(u, v) =
    convexHull ℝ (S : Set Pt) ∩ (line[ℝ, u.val, v.val] : Set Pt) := rfl

theorem mem_sideOfEdge (hu : u ∈ e) : u.val ∈ sideOfEdge e := by
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hu
  exact ⟨subset_convexHull ℝ _ u.property, left_mem_affineSpan_pair ..⟩

theorem isHullSide_sideOfEdge (he : e ∈ boundaryEdges S) : IsHullSide S (sideOfEdge e) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h := mem_boundaryEdges.mp he
    obtain ⟨f, hf, hab⟩ := h.support
    let J := f.toExposed (convexHull ℝ (S : Set Pt))
    have ha : a.val ∈ J := ⟨subset_convexHull ℝ _ a.property, hf.2⟩
    have hb : b.val ∈ J := ⟨subset_convexHull ℝ _ b.property, (hf.of_eq hab).2⟩
    have hj : IsHullSide S J := ⟨⟨_, ha, _, hb, h.ne⟩, f, hf.1, rfl⟩
    rwa [sideOfEdge_mk, ← hj.eq_inter_line ha hb h.ne]

theorem IsHullSide.exists_sideOfEdge (h : IsHullSide S H) (hu : u.val ∈ H) :
    ∃ v : S, s(u, v) ∈ boundaryEdges S ∧ sideOfEdge s(u, v) = H := by
  let X := S.filter fun q => q ∈ H ∧ q ≠ u.val
  have hx : X.Nonempty := by
    obtain ⟨a, b, hab, he⟩ := h.eq_segment
    by_cases ha : a.val = u.val
    · exact ⟨b.val, mem_filter.mpr ⟨b.property, he.symm ▸ right_mem_segment ..,
        ha ▸ Subtype.coe_ne_coe.mpr hab.symm⟩⟩
    exact ⟨a.val, mem_filter.mpr ⟨a.property, he.symm ▸ left_mem_segment .., ha⟩⟩
  obtain ⟨q, hq, hmin⟩ := X.exists_min_image (dist u.val) hx
  obtain ⟨hqs, hqH, hqu⟩ := mem_filter.mp hq
  refine ⟨⟨q, hqs⟩, mem_boundaryEdges.mpr ⟨hqu.symm, Set.disjoint_left.mpr ?_, ?_⟩,
    (h.eq_inter_line hu hqH hqu.symm).symm⟩
  · intro z hz hzs
    have hzu : z ≠ u.val := by rintro rfl; exact hqu.symm (left_mem_openSegment_iff.mp hz)
    have hzq : z ≠ q := by rintro rfl; exact hqu.symm (right_mem_openSegment_iff.mp hz)
    have hzH := (h.isExposed.convex (convex_convexHull ℝ _)).openSegment_subset hu hqH hz
    have hd := (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hz)).dist_add_dist
    exact ((lt_add_of_pos_right _ (dist_pos.mpr hzq)).trans_eq hd).not_ge
      (hmin z (mem_filter.mpr ⟨hzs, hzH, hzu⟩))
  obtain ⟨f, hf, he⟩ := h.support
  rw [he] at hu hqH
  exact ⟨f, ⟨hf, hu.2⟩, (hu.2 _ hqH.1).antisymm (hqH.2 _ hu.1)⟩

noncomputable def hullSides (S : Finset Pt) : Finset (Set Pt) :=
  (boundaryEdges S).image sideOfEdge

theorem mem_hullSides : H ∈ hullSides S ↔ IsHullSide S H := by
  rw [hullSides, mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact isHullSide_sideOfEdge he
  intro h
  obtain ⟨a, b, _, he⟩ := h.eq_segment
  obtain ⟨v, hv, hv'⟩ := h.exists_sideOfEdge (u := a) (he.symm ▸ left_mem_segment ..)
  exact ⟨s(a, v), hv, hv'⟩

noncomputable def incidentSides (S : Finset Pt) (p : Pt) : Finset (Set Pt) :=
  (hullSides S).filter (p ∈ ·)

@[simp] theorem mem_incidentSides :
    H ∈ incidentSides S p ↔ H ∈ hullSides S ∧ p ∈ H := mem_filter

theorem incidentSides_eq_image (u : S) :
    incidentSides S u.val = ((boundaryEdges S).filter (u ∈ ·)).image sideOfEdge := by
  ext H
  rw [mem_incidentSides, mem_hullSides, mem_image]
  constructor
  · rintro ⟨h, hu⟩
    obtain ⟨v, hv, he⟩ := h.exists_sideOfEdge hu
    exact ⟨s(u, v), mem_filter.mpr ⟨hv, Sym2.mem_mk_left ..⟩, he⟩
  rintro ⟨e, he, rfl⟩
  exact ⟨isHullSide_sideOfEdge (mem_filter.mp he).1, mem_sideOfEdge (mem_filter.mp he).2⟩

theorem sideOfEdge_eq_iff_sbtw (hv : s(u, v) ∈ boundaryEdges S)
    (hw : s(u, w) ∈ boundaryEdges S) (hne : v ≠ w) :
    sideOfEdge s(u, v) = sideOfEdge s(u, w) ↔ Sbtw ℝ v.val u.val w.val := by
  have hv' := mem_boundaryEdges.mp hv
  have hw' := mem_boundaryEdges.mp hw
  constructor
  · intro he
    have hm := mem_sideOfEdge (Sym2.mem_mk_right u w)
    rw [← he, sideOfEdge_mk] at hm
    have hc := collinear_triple_of_mem_affineSpan_pair (right_mem_affineSpan_pair ℝ u.val v.val)
      (left_mem_affineSpan_pair ℝ u.val v.val) hm.2
    rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact ⟨h, hv'.ne, hw'.ne⟩
    · exact (Set.disjoint_left.mp hv'.clear (mem_openSegment_of_ne_left_right hw'.ne
        (Subtype.coe_ne_coe.mpr hne) h.mem_segment) w.property).elim
    exact (Set.disjoint_left.mp hw'.clear (mem_openSegment_of_ne_left_right hv'.ne
      (Subtype.coe_ne_coe.mpr hne.symm) h.symm.mem_segment) v.property).elim
  intro h
  have hm : v.val ∈ line[ℝ, u.val, w.val] :=
    h.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hw'.ne
  rw [sideOfEdge_mk, sideOfEdge_mk,
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hm hv'.ne]

variable (D : DelaunayTriangulation S)
include D

theorem incidentSides_eq_pair (hv : s(u, v) ∈ boundaryEdges S)
    (hw : s(u, w) ∈ boundaryEdges S) (hne : v ≠ w) :
    incidentSides S u.val = {sideOfEdge s(u, v), sideOfEdge s(u, w)} := by
  have hu : u.val ∈ hullSites S := mem_hullSites.mpr
    ⟨u.property, boundaryEdge_subset_frontier hv (left_mem_segment ..)⟩
  have he : (boundaryEdges S).filter (u ∈ ·) = {s(u, v), s(u, w)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hv, Sym2.mem_mk_left ..⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw, Sym2.mem_mk_left ..⟩))) ?_
    rw [card_boundaryEdges_at D hu, card_pair_eq_two_iff.mpr (mt Sym2.congr_right.mp hne)]
  rw [incidentSides_eq_image, he, image_insert, image_singleton]

theorem card_incidentSides_pair (hv : s(u, v) ∈ boundaryEdges S)
    (hw : s(u, w) ∈ boundaryEdges S) (hne : v ≠ w) :
    (incidentSides S u.val).card = if Sbtw ℝ v.val u.val w.val then 1 else 2 := by
  rw [incidentSides_eq_pair D hv hw hne]
  split_ifs with h
  · rw [(sideOfEdge_eq_iff_sbtw hv hw hne).mpr h, pair_eq_singleton, card_singleton]
  exact card_pair_eq_two_iff.mpr (mt (sideOfEdge_eq_iff_sbtw hv hw hne).mp h)

theorem incidentSides_nonempty_iff (hp : p ∈ S) :
    (incidentSides S p).Nonempty ↔ p ∈ hullSites S := by
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨hs, hm⟩ := mem_incidentSides.mp hH
    exact mem_hullSites.mpr ⟨hp, (mem_hullSides.mp hs).subset_frontier hm⟩
  intro h
  rw [incidentSides_eq_image (⟨p, hp⟩ : S), image_nonempty, ← card_pos,
    card_boundaryEdges_at D h]
  decide

theorem card_incidentSides_le (hp : p ∈ S) :
    (incidentSides S p).card ≤ if p ∈ hullSites S then 2 else 0 := by
  split_ifs with h
  · rw [incidentSides_eq_image (⟨p, hp⟩ : S)]
    exact card_image_le.trans_eq (card_boundaryEdges_at D h)
  exact Nat.le_zero.mpr (card_eq_zero.mpr
    (not_nonempty_iff_eq_empty.mp (mt (incidentSides_nonempty_iff D hp).mp h)))

end DelaunayChains.IntegerCoordinates
