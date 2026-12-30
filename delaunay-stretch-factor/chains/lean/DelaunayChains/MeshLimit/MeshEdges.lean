module

public import DelaunayChains.MeshLimit.MeshTriangulation

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set

variable {S : Finset Pt} {T : Triangle} {a b p : Pt}

theorem CyclicChord.exposed_triangle (h : CyclicChord T.circumdisk (T.vertices : Set Pt) a b) :
    IsExposed ℝ T.region (segment ℝ a b) := by
  refine h.exposed_or_diagonal.resolve_right fun d => ?_
  have hlt := d.cut_ncard_lt T.vertices.finite_toSet
  rw [ncard_coe_finset, T.card_vertices] at hlt
  exact hlt.not_ge (three_le_ncard_of_not_collinear
    (T.vertices.finite_toSet.subset (cutVertices_subset ..)) d.cut_noncollinear)

variable (A : DelaunayTriangulation S) {u v w z : S}

theorem adj_vertices_of_mem_region (he : A.graph.Adj u v) (hT : T ∈ A.triangles)
    (hp : p ∈ openSegment ℝ u.val v.val) (ht : p ∈ T.region) :
    u.val ∈ T.vertices ∧ v.val ∈ T.vertices := by
  obtain ⟨hne, U, hU, hu, hv⟩ := he
  have c : CyclicChord U.circumdisk (U.vertices : Set Pt) u.val v.val :=
    ⟨U.on_circle, hu, hv, Subtype.coe_ne_coe.mpr hne⟩
  have hm := (A.common_face U hU T hT).subset
    ⟨c.segment_subset (openSegment_subset_segment _ _ _ hp), ht⟩
  obtain ⟨hu', hv'⟩ := c.endpoints_of_exposed U.vertices.finite_toSet c.exposed_triangle
    inter_subset_left hm hp
  exact ⟨hu'.2, hv'.2⟩

theorem adj_eq_of_meet (he : A.graph.Adj u v) (hf : A.graph.Adj w z)
    (hp : p ∈ openSegment ℝ u.val v.val) (hq : p ∈ openSegment ℝ w.val z.val) :
    s(u.val, v.val) = s(w.val, z.val) := by
  obtain ⟨hne, T, hT, hw, hz⟩ := hf
  have c : CyclicChord T.circumdisk (T.vertices : Set Pt) w.val z.val :=
    ⟨T.on_circle, hw, hz, Subtype.coe_ne_coe.mpr hne⟩
  obtain ⟨hu, hv⟩ := adj_vertices_of_mem_region A he hT hp
    (c.segment_subset (openSegment_subset_segment _ _ _ hq))
  have hm : p ∈ convexHull ℝ ({u.val, v.val} : Set Pt) := by
    rw [convexHull_pair]
    exact openSegment_subset_segment _ _ _ hp
  obtain ⟨hw', hz'⟩ := c.endpoints_of_exposed T.vertices.finite_toSet c.exposed_triangle
    (pair_subset hu hv) hm hq
  rw [Sym2.eq_iff, ← pair_eq_pair_iff]
  exact (eq_of_subset_of_ncard_le (pair_subset hw' hz')
    (by rw [ncard_pair (Subtype.coe_ne_coe.mpr he.1), ncard_pair c.ne])).symm

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D)
  {n : ℕ} {O : Disk} {u v : M.sites n}

theorem adj_triangle_in_cell (he : (M.triangulation C n).graph.Adj u v)
    (hO : O ∈ retainedDisks (M.sites n)) (hp : p ∈ openSegment ℝ u.val v.val)
    (ho : p ∈ O.face (M.sites n)) :
    ∃ T ∈ (M.triangulation C n).triangles,
      T.circumdisk = O ∧ u.val ∈ T.vertices ∧ v.val ∈ T.vertices := by
  obtain ⟨T, ht, hpt⟩ := (triangulateCell hO (D.prescribed_noncrossing n C)).cover p ho
  obtain ⟨hT, hc⟩ := (M.mem_triangulateCell_iff C hO).mp ht
  exact ⟨T, hT, hc, adj_vertices_of_mem_region _ he hT hp hpt⟩

theorem adj_gridVertices {i : ℕ} {z : ℤ × ℤ} (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i)
    (he : (M.triangulation C n).graph.Adj u v) (hp : p ∈ openSegment ℝ u.val v.val)
    (hg : p ∈ convexHull ℝ ((D.square i).gridVertices n z : Set Pt)) :
    u.val ∈ (D.square i).gridVertices n z ∧ v.val ∈ (D.square i).gridVertices n z := by
  rw [← M.gridDisk_boundarySites hi hd] at hg
  obtain ⟨T, hT, hc, hu, hv⟩ := M.adj_triangle_in_cell C he (M.gridDisk_retained hi hd) hp hg
  have hs := (M.triangulation C n).vertices_subset_boundarySites hT
  rw [hc, M.gridDisk_boundarySites hi hd] at hs
  exact ⟨hs hu, hs hv⟩

end FiniteMesh

end DelaunayChains.MeshLimit
