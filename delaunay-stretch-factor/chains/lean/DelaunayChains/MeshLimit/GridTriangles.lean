module

public import DelaunayChains.MeshLimit.MeshEdges
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set

namespace OrientedSquare

variable (B : OrientedSquare) (n : ℕ) (z : ℤ × ℤ)

def otherDiagonal : Pt × Pt :=
  (B.latticePoint (meshStep n) z, B.latticePoint (meshStep n) (z.1 + 1, z.2 + 1))

theorem gridVertices_eq :
    (B.gridVertices n z : Set Pt) = {(B.diagonal n z).1, (B.diagonal n z).2} ∪
      {(B.otherDiagonal n z).1, (B.otherDiagonal n z).2} := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨⟨a, b⟩, hw, rfl⟩ := Finset.mem_image.mp hp
    simp only [cornerIndices, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [diagonal, otherDiagonal]
  · refine union_subset (pair_subset_iff.mpr (B.diagonal_mem n z)) (pair_subset ?_ ?_)
    all_goals
      apply Finset.mem_image_of_mem
      simp [cornerIndices]

theorem otherDiagonal_ne : (B.otherDiagonal n z).1 ≠ (B.otherDiagonal n z).2 := by
  simp [otherDiagonal, (B.latticePoint_injective (meshStep_pos n)).eq_iff, Prod.ext_iff]

theorem diagonals_ne :
    s((B.otherDiagonal n z).1, (B.otherDiagonal n z).2) ≠
      s((B.diagonal n z).1, (B.diagonal n z).2) := by
  simp [otherDiagonal, diagonal,
    (B.latticePoint_injective (meshStep_pos n)).eq_iff, Prod.ext_iff]

theorem diagonal_midpoints :
    midpoint ℝ (B.otherDiagonal n z).1 (B.otherDiagonal n z).2 =
      midpoint ℝ (B.diagonal n z).1 (B.diagonal n z).2 := by
  have hm (a b : Pt) : midpoint ℝ (B.placement a) (B.placement b) =
      B.placement (midpoint ℝ a b) := (B.placement.toAffineEquiv.map_midpoint a b).symm
  simp only [otherDiagonal, diagonal, latticePoint, hm, midpoint_eq_smul_add]
  congr 2
  ext j
  fin_cases j <;> simp [add_comm]

def IsGridTriangle (V : Set Pt) : Prop :=
  ∃ p ∈ ({(B.otherDiagonal n z).1, (B.otherDiagonal n z).2} : Set Pt),
    V = {p, (B.diagonal n z).1, (B.diagonal n z).2}

theorem IsGridTriangle.subset_gridVertices {B : OrientedSquare} {n : ℕ} {z : ℤ × ℤ}
    {V : Set Pt} (h : B.IsGridTriangle n z V) : V ⊆ (B.gridVertices n z : Set Pt) := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [gridVertices_eq]
  exact insert_subset (.inr hp) subset_union_left

def gridDirections : Set Pt :=
  {B.placement.linearIsometryEquiv !₂[1, 0], B.placement.linearIsometryEquiv !₂[0, 1],
    B.placement.linearIsometryEquiv !₂[1, -1]}

private def indexSteps : Set (ℤ × ℤ) := {(1, 0), (0, 1), (1, -1)}

private theorem index_step {a b : ℤ × ℤ} (ha : a ∈ cornerIndices z) (hb : b ∈ cornerIndices z)
    (hne : a ≠ b) (hno : s(a, b) ≠ s(z, (z.1 + 1, z.2 + 1))) :
    b - a ∈ indexSteps ∨ a - b ∈ indexSteps := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [cornerIndices, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ⟨rfl | rfl, rfl | rfl⟩ <;> rcases hb with ⟨rfl | rfl, rfl | rfl⟩ <;>
    simp [indexSteps, Prod.ext_iff] at hne hno ⊢

private theorem vector_of_index_step {a b : ℤ × ℤ} (h : b - a ∈ indexSteps) :
    ∃ v ∈ B.gridDirections,
      B.latticePoint (meshStep n) b - B.latticePoint (meshStep n) a = meshStep n • v := by
  let d (w : ℤ × ℤ) := B.placement.linearIsometryEquiv !₂[w.1, w.2]
  have hd : ∀ w ∈ indexSteps, d w ∈ B.gridDirections := by
    rintro w (rfl | rfl | rfl) <;> simp [d, gridDirections]
  refine ⟨_, hd _ h, ?_⟩
  simp only [latticePoint, ← vsub_eq_sub, ← B.placement.map_vsub, d,
    ← LinearIsometryEquiv.map_smul]
  congr 1
  ext j
  fin_cases j <;> simp <;> ring

theorem grid_direction {p q : Pt} (hp : p ∈ B.gridVertices n z) (hq : q ∈ B.gridVertices n z)
    (hne : p ≠ q) (hno : s(p, q) ≠ s((B.otherDiagonal n z).1, (B.otherDiagonal n z).2)) :
    ∃ v ∈ B.gridDirections, q - p = meshStep n • v ∨ p - q = meshStep n • v := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
  rcases index_step z ha hb (ne_of_apply_ne _ hne)
      (ne_of_apply_ne (Sym2.map (B.latticePoint (meshStep n))) hno) with h | h
  · obtain ⟨v, hv, he⟩ := B.vector_of_index_step n h
    exact ⟨v, hv, .inl he⟩
  · obtain ⟨v, hv, he⟩ := B.vector_of_index_step n h
    exact ⟨v, hv, .inr he⟩

end OrientedSquare

theorem triangle_eq_of_vertices_eq {T R : Triangle} (h : T.vertices = R.vertices) :
    T = R := by
  have hc : T.circumdisk = R.circumdisk :=
    T.circumdisk_eq_of_vertices_subset_circle (by rw [h]; exact R.on_circle)
  cases T
  cases R
  rw [Triangle.mk.injEq]
  exact ⟨h, hc⟩

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D) {n i : ℕ} {z : ℤ × ℤ}
  {u v : M.sites n} {T : Triangle} {p : Pt}

theorem adj_ne_otherDiagonal (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i)
    (he : (M.triangulation C n).graph.Adj u v) :
    s(u.val, v.val) ≠ s(((D.square i).otherDiagonal n z).1, ((D.square i).otherDiagonal n z).2) := by
  intro eq
  let d := (D.square i).diagonal n z
  have hm : midpoint ℝ d.1 d.2 ∈ edgeInterior s(u.val, v.val) := by
    rw [eq, ← (D.square i).diagonal_midpoints n z]
    exact midpoint_mem_openSegment _ _
  exact (D.square i).diagonals_ne n z (eq.symm.trans
    (adj_eq_of_meet _ he (M.diagonal_adj C hi hd) hm (midpoint_mem_openSegment _ _)))

theorem otherDiagonal_not_both (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i)
    (hT : T ∈ (M.triangulation C n).triangles) :
    ¬ (((D.square i).otherDiagonal n z).1 ∈ T.vertices ∧
        ((D.square i).otherDiagonal n z).2 ∈ T.vertices) := by
  rintro ⟨ha, hb⟩
  have hs := (M.triangulation C n).vertices_subset T hT
  exact M.adj_ne_otherDiagonal C hi hd (u := ⟨_, hs ha⟩) (v := ⟨_, hs hb⟩)
    ⟨Subtype.coe_ne_coe.mp ((D.square i).otherDiagonal_ne n z), T, hT, ha, hb⟩ rfl

theorem grid_triangle_at (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i)
    (hT : T ∈ (M.triangulation C n).triangles) (hc : T.circumdisk = (D.square i).gridDisk n z)
    (hp : p ∈ ({((D.square i).otherDiagonal n z).1, ((D.square i).otherDiagonal n z).2} : Set Pt))
    (ht : p ∈ T.vertices) :
    (T.vertices : Set Pt) = {p, ((D.square i).diagonal n z).1, ((D.square i).diagonal n z).2} := by
  have hn := M.otherDiagonal_not_both C hi hd hT
  have hsub := (M.triangulation C n).vertices_subset_boundarySites hT
  rw [hc, M.gridDisk_boundarySites hi hd, OrientedSquare.gridVertices_eq] at hsub
  refine eq_of_subset_of_ncard_le ?_ ?_
  · intro q hq
    rcases hsub hq with h | h
    · exact .inr h
    rcases hp with rfl | rfl <;> rcases h with rfl | rfl
    · exact .inl rfl
    · exact (hn ⟨ht, hq⟩).elim
    · exact (hn ⟨hq, ht⟩).elim
    · exact .inl rfl
  · rw [ncard_coe_finset, T.card_vertices]
    exact (ncard_insert_le p _).trans (by rw [ncard_pair ((D.square i).diagonal_ne n z)])

theorem grid_triangles_iff (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) (V : Set Pt) :
    (∃ T ∈ (M.triangulation C n).triangles,
      T.circumdisk = (D.square i).gridDisk n z ∧ (T.vertices : Set Pt) = V) ↔
    (D.square i).IsGridTriangle n z V := by
  have hV := (M.gridDisk_boundarySites hi hd).trans ((D.square i).gridVertices_eq n z)
  constructor
  · rintro ⟨T, hT, hc, rfl⟩
    have hs := (M.triangulation C n).vertices_subset_boundarySites hT
    rw [hc, hV] at hs
    obtain ⟨p, ht, hn⟩ := exists_mem_notMem_of_ncard_lt_ncard
      (show ({((D.square i).diagonal n z).1, ((D.square i).diagonal n z).2} : Set Pt).ncard <
          (T.vertices : Set Pt).ncard by
        rw [ncard_pair ((D.square i).diagonal_ne n z), ncard_coe_finset, T.card_vertices]
        decide)
    have hp := (hs ht).resolve_left hn
    exact ⟨p, hp, M.grid_triangle_at C hi hd hT hc hp ht⟩
  · rintro ⟨p, hp, rfl⟩
    have hO := M.gridDisk_retained hi hd
    obtain ⟨T, ht, hpt⟩ := (triangulateCell hO (D.prescribed_noncrossing n C)).uses_vertex
      (hV.symm.subset (.inr hp))
    obtain ⟨hT, hc⟩ := (M.mem_triangulateCell_iff C hO).mp ht
    exact ⟨T, hT, hc, M.grid_triangle_at C hi hd hT hc hp hpt⟩

theorem card_gridCell_triangles (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    (triangulateCell (M.gridDisk_retained hi hd) (D.prescribed_noncrossing n C)).triangles.card =
      2 := by
  classical
  let d := (D.square i).diagonal n z
  let o := (D.square i).otherDiagonal n z
  obtain ⟨T, hT, hcT, ht⟩ := (M.grid_triangles_iff C hi hd {o.1, d.1, d.2}).mpr
    ⟨o.1, .inl rfl, rfl⟩
  obtain ⟨R, hR, hcR, hr⟩ := (M.grid_triangles_iff C hi hd {o.2, d.1, d.2}).mpr
    ⟨o.2, .inr rfl, rfl⟩
  have hne : T ≠ R := by
    rintro rfl
    exact M.otherDiagonal_not_both C hi hd hT
      ⟨ht.symm.subset (mem_insert ..), hr.symm.subset (mem_insert ..)⟩
  refine Finset.card_eq_two.mpr ⟨T, R, hne, ?_⟩
  ext Q
  rw [M.mem_triangulateCell_iff C _, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hQ, hcQ⟩
    obtain ⟨p, hp, he⟩ := (M.grid_triangles_iff C hi hd _).mp ⟨Q, hQ, hcQ, rfl⟩
    rcases hp with rfl | rfl
    · exact .inl (triangle_eq_of_vertices_eq (Finset.coe_injective (he.trans ht.symm)))
    · exact .inr (triangle_eq_of_vertices_eq (Finset.coe_injective (he.trans hr.symm)))
  · rintro (rfl | rfl)
    · exact ⟨hT, hcT⟩
    · exact ⟨hR, hcR⟩

theorem adj_gridDirection (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i)
    (he : (M.triangulation C n).graph.Adj u v) (hp : p ∈ openSegment ℝ u.val v.val)
    (hg : p ∈ convexHull ℝ ((D.square i).gridVertices n z : Set Pt)) :
    ∃ w ∈ (D.square i).gridDirections,
      v.val - u.val = meshStep n • w ∨ u.val - v.val = meshStep n • w := by
  obtain ⟨hu, hv⟩ := M.adj_gridVertices C hi hd he hp hg
  exact (D.square i).grid_direction n z hu hv (Subtype.coe_ne_coe.mpr he.1)
    (M.adj_ne_otherDiagonal C hi hd he)

end FiniteMesh

end DelaunayChains.MeshLimit
