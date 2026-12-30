import DelaunayChains.IntegerCoordinates.BoundarySubdivision

namespace DelaunayChains.IntegerCoordinates
open Finset

variable {S : Finset Pt} {H : Set Pt} {p q z : Pt} {f : Pt →L[ℝ] ℝ}

structure IsHullSide (S : Finset Pt) (H : Set Pt) : Prop where
  nontrivial : H.Nontrivial
  support : ∃ f : Pt →L[ℝ] ℝ, f ≠ 0 ∧ H = f.toExposed (convexHull ℝ (S : Set Pt))

theorem IsHullSide.isExposed (h : IsHullSide S H) :
    IsExposed ℝ (convexHull ℝ (S : Set Pt)) H := by
  obtain ⟨f, _, rfl⟩ := h.support
  exact ContinuousLinearMap.toExposed.isExposed

theorem IsHullSide.subset_frontier (h : IsHullSide S H) :
    H ⊆ frontier (convexHull ℝ (S : Set Pt)) := by
  obtain ⟨f, hf, rfl⟩ := h.support
  exact fun _ hz => Supports.frontier ⟨hf, hz.2⟩ hz.1

theorem mem_line_iff_of_eq (hf : f ≠ 0) (hpq : p ≠ q) (he : f q = f p) :
    z ∈ line[ℝ, p, q] ↔ f z = f p := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, he, sub_self,
      smul_zero, zero_add]
  intro hz
  obtain ⟨t, ht⟩ := ker_smul hf (sub_ne_zero.mpr hpq.symm)
    (by rw [map_sub, he, sub_self]) (show f (z - p) = 0 by rw [map_sub, hz, sub_self])
  exact ⟨t, by rw [AffineMap.lineMap_apply_module', ht, sub_add_cancel]⟩

theorem IsHullSide.eq_inter_line (h : IsHullSide S H) (hp : p ∈ H) (hq : q ∈ H)
    (hpq : p ≠ q) : H = convexHull ℝ (S : Set Pt) ∩ (line[ℝ, p, q] : Set Pt) := by
  obtain ⟨f, hf, rfl⟩ := h.support
  have he : f q = f p := (hp.2 _ hq.1).antisymm (hq.2 _ hp.1)
  ext z
  rw [Set.mem_inter_iff, AffineSubspace.mem_coe, mem_line_iff_of_eq hf hpq he]
  exact ⟨fun hz => ⟨hz.1, (hp.2 _ hz.1).antisymm (hz.2 _ hp.1)⟩,
    fun hz => ⟨hz.1, fun x hx => (hp.2 x hx).trans_eq hz.2.symm⟩⟩

theorem IsHullSide.eq_segment (h : IsHullSide S H) :
    ∃ a b : S, a ≠ b ∧ H = segment ℝ a.val b.val := by
  let X := (S : Set Pt) ∩ H
  have hc := h.isExposed.convex (convex_convexHull ℝ _)
  have hgen : H = convexHull ℝ X := by
    rw [show X = (S : Set Pt) ∩ H from rfl, ← ChainReduction.convexHull_inter_of_isExtreme
      (convex_convexHull ℝ _) hc h.isExposed.isExtreme (subset_convexHull ℝ _),
      Set.inter_eq_right.mpr h.isExposed.subset]
  obtain ⟨p, hp, q, hq, hpq⟩ := h.nontrivial
  let L : ℝ →ᵃ[ℝ] Pt := AffineMap.lineMap p q
  have param (z) (hz : z ∈ H) : ∃ t, L t = z := by
    rw [h.eq_inter_line hp hq hpq] at hz
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz.2
  have hfin : X.Finite := S.finite_toSet.subset Set.inter_subset_left
  have hk := (hfin.preimage (AffineMap.lineMap_injective ℝ hpq).injOn).isCompact
  have hne : (L ⁻¹' X).Nonempty := by
    obtain ⟨z, hz⟩ := convexHull_nonempty_iff.mp (hgen ▸ h.nontrivial.nonempty :
      (convexHull ℝ X).Nonempty)
    obtain ⟨t, ht⟩ := param z hz.2
    exact ⟨t, show L t ∈ X by rwa [ht]⟩
  obtain ⟨a, ha⟩ := hk.exists_isLeast hne
  obtain ⟨b, hb⟩ := hk.exists_isGreatest hne
  have ha' : L a ∈ X := ha.1
  have hb' : L b ∈ X := hb.1
  have he : H = segment ℝ (L a) (L b) := by
    refine Set.Subset.antisymm ?_ (hc.segment_subset ha'.2 hb'.2)
    rw [hgen]
    refine convexHull_min ?_ (convex_segment ..)
    rw [← image_segment, segment_eq_Icc (ha.2 hb.1)]
    intro z hz
    obtain ⟨t, rfl⟩ := param z hz.2
    exact ⟨t, ⟨ha.2 hz, hb.2 hz⟩, rfl⟩
  refine ⟨⟨L a, ha'.1⟩, ⟨L b, hb'.1⟩, fun hab => h.nontrivial.not_subsingleton ?_, he⟩
  rw [he, show L a = L b from congrArg Subtype.val hab, segment_same]
  exact Set.subsingleton_singleton

def FrontierSegment (S : Finset Pt) (H : Set Pt) : Prop :=
  H ⊆ frontier (convexHull ℝ (S : Set Pt)) ∧ ∃ a b : Pt, a ≠ b ∧ H = segment ℝ a b

theorem IsHullSide.frontierSegment (h : IsHullSide S H) : FrontierSegment S H := by
  obtain ⟨a, b, hab, he⟩ := h.eq_segment
  exact ⟨h.subset_frontier, a.val, b.val, Subtype.coe_ne_coe.mpr hab, he⟩

theorem FrontierSegment.exists_hullSide (h : FrontierSegment S H)
    (D : DelaunayTriangulation S) : ∃ J, IsHullSide S J ∧ H ⊆ J := by
  obtain ⟨hs, a, b, hab, rfl⟩ := h
  let K := convexHull ℝ (S : Set Pt)
  have hK : segment ℝ a b ⊆ K :=
    hs.trans (frontier_subset_iff_isClosed.mpr (S.finite_toSet.isClosed_convexHull ℝ))
  obtain ⟨f, hf⟩ := exists_support D (hs (midpoint_mem_segment ..))
  have hm : midpoint ℝ a b ∈ f.toExposed K := ⟨hK (midpoint_mem_segment ..), hf.2⟩
  have he : IsExposed ℝ K (f.toExposed K) := ContinuousLinearMap.toExposed.isExposed
  have ha := hK (left_mem_segment ..)
  have hb := hK (right_mem_segment ..)
  have ha' := he.isExtreme.left_mem_of_mem_openSegment ha hb hm (midpoint_mem_openSegment ..)
  have hb' := he.isExtreme.right_mem_of_mem_openSegment ha hb hm (midpoint_mem_openSegment ..)
  exact ⟨_, ⟨⟨a, ha', b, hb', hab⟩, f, hf.1, rfl⟩,
    (he.convex (convex_convexHull ℝ _)).segment_subset ha' hb'⟩

theorem isHullSide_iff_maximal (D : DelaunayTriangulation S) :
    IsHullSide S H ↔ Maximal (FrontierSegment S) H := by
  constructor
  · intro h
    refine ⟨h.frontierSegment, fun J hJ hs => ?_⟩
    obtain ⟨I, hi, hji⟩ := hJ.exists_hullSide D
    obtain ⟨p, hp, q, hq, hpq⟩ := h.nontrivial
    have he := (h.eq_inter_line hp hq hpq).trans
      (hi.eq_inter_line (hji (hs hp)) (hji (hs hq)) hpq).symm
    exact he.symm ▸ hji
  intro h
  obtain ⟨J, hj, hs⟩ := h.1.exists_hullSide D
  exact (h.eq_of_subset hj.frontierSegment hs).symm ▸ hj

end DelaunayChains.IntegerCoordinates
