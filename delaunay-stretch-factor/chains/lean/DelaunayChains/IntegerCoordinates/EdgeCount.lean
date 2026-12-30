import DelaunayChains.IntegerCoordinates.EdgeSides
import DelaunayChains.IntegerCoordinates.FaceCount

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

local instance : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩

noncomputable def edgeForm (a b : Pt) : Pt →L[ℝ] ℝ := planeOrientation.areaForm' (b - a)

theorem edgeForm_ne_zero {a b : Pt} (hne : a ≠ b) : edgeForm a b ≠ 0 := by
  intro he
  have hn := (inner_self_ne_zero (𝕜 := ℝ)).mpr (sub_ne_zero.mpr hne.symm)
  rw [← planeOrientation.areaForm_rightAngleRotation_right] at hn
  exact hn (congrArg (fun f : Pt →L[ℝ] ℝ => f (planeOrientation.rightAngleRotation (b - a))) he)

theorem edgeForm_eq (a b : Pt) : edgeForm a b b = edgeForm a b a := by
  rw [← sub_eq_zero, ← map_sub]
  exact planeOrientation.areaForm_apply_self _

variable {S : Finset Pt} {u v : S} {e : Sym2 S} (D : DelaunayTriangulation S)
include D

theorem midpoint_mem_frontier_iff (huv : D.graph.Adj u v) :
    midpoint ℝ u.val v.val ∈ frontier (convexHull ℝ (S : Set Pt)) ↔
      s(u, v) ∈ boundaryEdges S := by
  refine ⟨fun hm => ?_, fun he => boundaryEdge_subset_frontier he (midpoint_mem_segment ..)⟩
  obtain ⟨f, hf⟩ := exists_support D hm
  have ha := hf.2 _ (subset_convexHull ℝ _ u.property)
  have hb := hf.2 _ (subset_convexHull ℝ _ v.property)
  have he : f (midpoint ℝ u.val v.val) = (f u.val + f v.val) / 2 := by
    rw [midpoint_eq_smul_add, map_smul, map_add, invOf_eq_inv, smul_eq_mul, div_eq_inv_mul]
  exact mem_boundaryEdges.mpr ⟨Subtype.coe_ne_coe.mpr huv.ne,
    D.disjoint_openSegment_sites_of_adj huv, f, hf.of_eq (by linarith only [ha, hb, he]),
    by linarith only [ha, hb, he]⟩

theorem card_edgeFaces_of_boundary (he : e ∈ boundaryEdges S) : (edgeFaces D e).card = 1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : D.graph.Adj u v := boundaryGraph_le D (mem_boundaryEdges.mp he)
    obtain ⟨f, hf, hfv⟩ := (mem_boundaryEdges.mp he).support
    obtain ⟨c, hc⟩ := hull_interior_nonempty D
    have hin : MeetsSide (-f) u.val (convexHull ℝ (S : Set Pt)) :=
      ⟨c, interior_subset hc, neg_lt_neg (hf.lt_of_interior hc)⟩
    obtain ⟨T, ⟨ht, _⟩, huniq⟩ := existsUnique_edgeFace_onSide D huv (congrArg Neg.neg hfv) hin
    refine card_eq_one_iff_existsUnique.mpr ⟨T, ht, fun U hu => huniq U ⟨hu, ?_⟩⟩
    by_contra hn
    obtain ⟨p, hp, hfp⟩ := (edgeFace_meetsSide_iff D hu hf.1 hfv).mpr hn
    have hs := D.vertices_subset U ((mem_edgeFaces D).mp hu).1
    exact hfp.not_ge (hf.2 p (convexHull_mono (coe_subset.mpr hs) hp))

theorem existsUnique_edgeFace_of_interior (huv : D.graph.Adj u v)
    (hi : midpoint ℝ u.val v.val ∈ interior (convexHull ℝ (S : Set Pt)))
    {f : Pt →L[ℝ] ℝ} (hf : f ≠ 0) (he : f v.val = f u.val) :
    ∃! T, T ∈ edgeFaces D s(u, v) ∧ MeetsSide f u.val T.region := by
  apply existsUnique_edgeFace_onSide D huv he
  by_contra hn
  have hs : Supports S u.val f := (not_meetsSide_iff hf).mp hn
  exact (hs.lt_of_interior hi).ne ((convex_hyperplane f.toLinearMap.isLinear
    (f u.val)).midpoint_mem rfl he)

theorem card_edgeFaces_of_interior (huv : D.graph.Adj u v)
    (hi : midpoint ℝ u.val v.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    (edgeFaces D s(u, v)).card = 2 := by
  have hf := edgeForm_ne_zero (Subtype.coe_ne_coe.mpr huv.ne)
  have he := edgeForm_eq u.val v.val
  obtain ⟨T, ⟨ht, hpos⟩, hT⟩ := existsUnique_edgeFace_of_interior D huv hi hf he
  obtain ⟨U, ⟨hu, hneg⟩, hU⟩ := existsUnique_edgeFace_of_interior D huv hi
    (neg_ne_zero.mpr hf) (congrArg Neg.neg he)
  have hne : T ≠ U := fun h => (edgeFace_meetsSide_iff D ht hf he).mp hpos (h.symm ▸ hneg)
  refine card_eq_two.mpr ⟨T, U, hne, ?_⟩
  ext V
  rw [mem_insert, mem_singleton]
  constructor
  · intro hv
    by_cases hn : MeetsSide (-edgeForm u.val v.val) u.val V.region
    · exact .inr (hU V ⟨hv, hn⟩)
    exact .inl (hT V ⟨hv, (edgeFace_meetsSide_iff D hv hf he).mpr hn⟩)
  rintro (rfl | rfl)
  exacts [ht, hu]

theorem card_edgeFaces (he : e ∈ D.graph.edgeFinset) :
    (edgeFaces D e).card = if e ∈ boundaryEdges S then 1 else 2 := by
  split_ifs with hb
  · exact card_edgeFaces_of_boundary D hb
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv := D.graph.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
    have hm : midpoint ℝ u.val v.val ∈ convexHull ℝ (S : Set Pt) :=
      segment_subset_convexHull u.property v.property (midpoint_mem_segment ..)
    exact card_edgeFaces_of_interior D huv ((mem_interior_iff_notMem_frontier hm).mpr
      (mt (midpoint_mem_frontier_iff D huv).mp hb))

theorem two_mul_card_edges :
    2 * D.graph.edgeFinset.card = 3 * D.triangles.card + (hullSites S).card := by
  have hs : boundaryEdges S ⊆ D.graph.edgeFinset := SimpleGraph.edgeFinset_mono (boundaryGraph_le D)
  have h (e) (he : e ∈ D.graph.edgeFinset) :
      (edgeFaces D e).card + (if e ∈ boundaryEdges S then 1 else 0) = 2 := by
    rw [card_edgeFaces D he]
    split <;> decide
  have hsum := sum_congr rfl h
  rw [sum_add_distrib, sum_card_edgeFaces, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr hs, sum_const, smul_eq_mul, mul_one, card_boundaryEdges D,
    sum_const, smul_eq_mul, mul_comm _ 2] at hsum
  exact hsum.symm

theorem card_edges_add :
    D.graph.edgeFinset.card + 3 + (hullSites S).card = 3 * S.card := by
  have hE := two_mul_card_edges D
  have hf := card_triangles_add D
  omega

theorem card_edges : D.graph.edgeFinset.card = 3 * S.card - 3 - (hullSites S).card := by
  have := card_edges_add D
  omega

end DelaunayChains.IntegerCoordinates
