import DelaunayChains.IntegerCoordinates.BoundarySubdivision

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {S : Finset Pt} {u v : S} {T U : Triangle}

def triangleEdges (S : Finset Pt) (T : Triangle) : Finset (Sym2 S) :=
  (T.vertices.subtype (· ∈ S)).offDiag.image Sym2.mk.uncurry

@[simp] theorem mem_triangleEdges :
    s(u, v) ∈ triangleEdges S T ↔ u ≠ v ∧ u.val ∈ T.vertices ∧ v.val ∈ T.vertices := by
  rw [triangleEdges, ← Sym2.filter_image_mk_not_isDiag, ← sym2_eq_image, mem_filter,
    mk_mem_sym2_iff, mem_subtype, mem_subtype, Sym2.mk_isDiag_iff, and_comm]

theorem card_triangleEdges (ht : T.vertices ⊆ S) : (triangleEdges S T).card = 3 := by
  rw [triangleEdges, Sym2.card_image_offDiag, card_subtype, filter_eq_self.mpr
    (fun _ h => ht h), T.card_vertices]
  decide

theorem triangle_affineIndependent (T : Triangle) :
    AffineIndependent ℝ ((↑) : T.vertices → Pt) := by
  rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ _ (n := 1)
    (by rw [Fintype.card_coe, T.card_vertices]), ← collinear_iff_finrank_le_one]
  simpa using T.noncollinear

variable (D : DelaunayTriangulation S)

def edgeFaces (e : Sym2 S) : Finset Triangle := D.triangles.filter (e ∈ triangleEdges S ·)

@[simp] theorem mem_edgeFaces :
    T ∈ edgeFaces D s(u, v) ↔
      T ∈ D.triangles ∧ u ≠ v ∧ u.val ∈ T.vertices ∧ v.val ∈ T.vertices := by
  rw [edgeFaces, mem_filter, mem_triangleEdges]

theorem triangleEdges_subset (ht : T ∈ D.triangles) : triangleEdges S T ⊆ D.graph.edgeFinset := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨hne, ha, hb⟩ := mem_triangleEdges.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (D.graph.mem_edgeSet.mpr ⟨hne, T, ht, ha, hb⟩)

theorem sum_card_edgeFaces :
    ∑ e ∈ D.graph.edgeFinset, (edgeFaces D e).card = 3 * D.triangles.card := by
  simp_rw [edgeFaces, card_eq_sum_ones, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (triangleEdges_subset D ht),
    sum_const, smul_eq_mul, card_triangleEdges (D.vertices_subset T ht)]

theorem edge_inter_region (huv : D.graph.Adj u v) (ht : T ∈ D.triangles) :
    segment ℝ u.val v.val ∩ T.region =
      convexHull ℝ (({u.val, v.val} : Set Pt) ∩ T.vertices) := by
  obtain ⟨U, hu, ha, hb⟩ := huv.2
  let A : Finset Pt := {u.val, v.val}
  have hA : A ⊆ U.vertices := insert_subset ha (singleton_subset_iff.mpr hb)
  have he : (A : Set Pt) = {u.val, v.val} := by simp [A]
  have hs : convexHull ℝ (A : Set Pt) ⊆ U.region := convexHull_mono (coe_subset.mpr hA)
  rw [← convexHull_pair, ← he, ← Set.inter_eq_self_of_subset_left hs, Set.inter_assoc,
    D.common_face U hu T ht, ← coe_inter, ← (triangle_affineIndependent U).convexHull_inter
      hA inter_subset_left, coe_inter, ← Set.inter_assoc,
    Set.inter_eq_self_of_subset_left (coe_subset.mpr hA)]

theorem mem_edgeFaces_iff_midpoint (huv : D.graph.Adj u v) :
    T ∈ edgeFaces D s(u, v) ↔ T ∈ D.triangles ∧ midpoint ℝ u.val v.val ∈ T.region := by
  rw [mem_edgeFaces D, and_iff_right huv.ne]
  refine and_congr_right fun ht => ⟨fun h => (convex_convexHull ℝ _).midpoint_mem
    (T.vertex_mem_region h.1) (T.vertex_mem_region h.2), fun hm => ?_⟩
  have h : midpoint ℝ u.val v.val ∈ convexHull ℝ (({u.val, v.val} : Set Pt) ∩ T.vertices) := by
    rw [← edge_inter_region D huv ht]
    exact ⟨midpoint_mem_segment .., hm⟩
  have hn := Set.disjoint_left.mp (D.disjoint_openSegment_sites_of_adj huv)
    (midpoint_mem_openSegment ..)
  constructor
  · by_contra ha
    have he : midpoint ℝ u.val v.val = v.val := convexHull_min (by
      rintro z ⟨rfl | hz, hzt⟩
      · exact (ha hzt).elim
      exact hz) (convex_singleton v.val) h
    exact hn (he.symm ▸ v.property)
  · by_contra hb
    have he : midpoint ℝ u.val v.val = u.val := convexHull_min (by
      rintro z ⟨hz | hz, hzt⟩
      · exact hz
      exact (hb (hz ▸ hzt)).elim) (convex_singleton u.val) h
    exact hn (he.symm ▸ u.property)

theorem edgeFaces_inter (ht : T ∈ edgeFaces D s(u, v)) (hu : U ∈ edgeFaces D s(u, v))
    (hne : T ≠ U) : T.region ∩ U.region = segment ℝ u.val v.val := by
  obtain ⟨ht, huv, ha, hb⟩ := (mem_edgeFaces D).mp ht
  obtain ⟨hu, _, ha', hb'⟩ := (mem_edgeFaces D).mp hu
  have hlt : (T.vertices ∩ U.vertices).card < 3 := by
    rw [← T.card_vertices]
    exact card_lt_card ⟨inter_subset_left, fun h => hne (vertices_injective
      (eq_of_subset_of_card_le (h.trans inter_subset_right)
        (by rw [T.card_vertices, U.card_vertices])))⟩
  have he : ({u.val, v.val} : Finset Pt) = T.vertices ∩ U.vertices :=
    eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨ha, ha'⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb, hb'⟩))) (by
        rw [card_pair_eq_two_iff.mpr (Subtype.coe_ne_coe.mpr huv)]
        omega)
  rw [D.common_face T ht U hu, ← coe_inter, ← he, coe_insert, coe_singleton, convexHull_pair]

end DelaunayChains.IntegerCoordinates
