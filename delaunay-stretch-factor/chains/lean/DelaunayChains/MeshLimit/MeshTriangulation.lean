module

public import DelaunayChains.MeshLimit.CyclicTriangulation
public import DelaunayChains.MeshLimit.LiftingFaces

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit.FiniteMesh

open Set

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D)
  {n : ℕ} {O : Disk} {T : Triangle} {a b : Pt}

theorem finite_meshTriangles (n : ℕ) :
    (⋃ O, ⋃ hO : O ∈ retainedDisks (M.sites n),
      ((triangulateCell hO (D.prescribed_noncrossing n C)).triangles : Set Triangle)).Finite :=
  (finite_retainedDisks (M.sites n)).biUnion' fun _ hO =>
    (triangulateCell hO (D.prescribed_noncrossing n C)).triangles.finite_toSet

def meshTriangles (n : ℕ) : Finset Triangle := (M.finite_meshTriangles C n).toFinset

theorem mem_meshTriangles :
    T ∈ M.meshTriangles C n ↔ ∃ O, ∃ hO : O ∈ retainedDisks (M.sites n),
      T ∈ (triangulateCell hO (D.prescribed_noncrossing n C)).triangles := by
  rw [meshTriangles, Set.Finite.mem_toFinset, mem_iUnion₂]
  rfl

theorem meshTriangles_cover {p : Pt} (hp : p ∈ convexHull ℝ (M.sites n : Set Pt)) :
    ∃ T ∈ M.meshTriangles C n, p ∈ T.region := by
  obtain ⟨O, hO, ho⟩ := exists_retained_face (M.noncollinear n) hp
  obtain ⟨T, ht, hT⟩ := (triangulateCell hO (D.prescribed_noncrossing n C)).cover p ho
  exact ⟨T, (M.mem_meshTriangles C).mpr ⟨O, hO, ht⟩, hT⟩

theorem sites_inter_region (hT : T ∈ M.meshTriangles C n) :
    (M.sites n : Set Pt) ∩ T.region = (T.vertices : Set Pt) := by
  obtain ⟨O, hO, ht⟩ := (M.mem_meshTriangles C).mp hT
  exact sites_inter_hull_contacts (retained_empty hO)
    ((triangulateCell hO (D.prescribed_noncrossing n C)).vertices_subset T ht)

theorem meshTriangles_common_face (hT : T ∈ M.meshTriangles C n)
    {U : Triangle} (hU : U ∈ M.meshTriangles C n) :
    T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt)) := by
  obtain ⟨O, hO, ht⟩ := (M.mem_meshTriangles C).mp hT
  obtain ⟨O', hO', hu⟩ := (M.mem_meshTriangles C).mp hU
  rcases eq_or_ne O O' with rfl | hne
  · exact (triangulateCell hO (D.prescribed_noncrossing n C)).common_face T ht U hu
  exact hull_inter_hull_of_distinct_cells hO hO' hne
    ((triangulateCell hO (D.prescribed_noncrossing n C)).vertices_subset T ht)
    ((triangulateCell hO' (D.prescribed_noncrossing n C)).vertices_subset U hu)

def triangulation (n : ℕ) : DelaunayTriangulation (M.sites n) where
  triangles := M.meshTriangles C n
  nonempty := by
    obtain ⟨T, hT, _⟩ := M.meshTriangles_cover C
      (subset_convexHull ℝ (M.sites n : Set Pt) (M.tips_mem n).1)
    exact ⟨T, hT⟩
  vertices_subset := fun _ hT _ hp => ((M.sites_inter_region C hT).symm.subset hp).1
  uses_sites := by
    intro p hp
    obtain ⟨T, hT, ht⟩ := M.meshTriangles_cover C (subset_convexHull ℝ (M.sites n : Set Pt) hp)
    exact ⟨T, hT, (M.sites_inter_region C hT).subset ⟨hp, ht⟩⟩
  cover := fun _ hp => M.meshTriangles_cover C hp
  common_face := fun _ hT _ hU => M.meshTriangles_common_face C hT hU
  empty_disk := by
    intro T hT p hp
    obtain ⟨O, hO, ht⟩ := (M.mem_meshTriangles C).mp hT
    rw [(triangulateCell hO (D.prescribed_noncrossing n C)).circumdisk_eq ht]
    exact Set.disjoint_left.mp (retained_empty hO) hp

theorem mem_triangulation_iff :
    T ∈ (M.triangulation C n).triangles ↔
      ∃ hO : T.circumdisk ∈ retainedDisks (M.sites n),
        T ∈ (triangulateCell hO (D.prescribed_noncrossing n C)).triangles := by
  constructor
  · intro hT
    obtain ⟨O, hO, ht⟩ := (M.mem_meshTriangles C).mp hT
    have he := (triangulateCell hO (D.prescribed_noncrossing n C)).circumdisk_eq ht
    subst O
    exact ⟨hO, ht⟩
  · exact fun ⟨hO, ht⟩ => (M.mem_meshTriangles C).mpr ⟨_, hO, ht⟩

theorem mem_triangulateCell_iff (hO : O ∈ retainedDisks (M.sites n)) :
    T ∈ (triangulateCell hO (D.prescribed_noncrossing n C)).triangles ↔
      T ∈ (M.triangulation C n).triangles ∧ T.circumdisk = O := by
  constructor
  · exact fun ht => ⟨(M.mem_meshTriangles C).mpr ⟨_, hO, ht⟩,
      (triangulateCell hO (D.prescribed_noncrossing n C)).circumdisk_eq ht⟩
  · rintro ⟨hT, rfl⟩
    exact ((M.mem_triangulation_iff C).mp hT).choose_spec

theorem circumdisks_eq (n : ℕ) :
    ((M.triangulation C n).circumdisks : Set Disk) = retainedDisks (M.sites n) := by
  ext O
  rw [Finset.mem_coe, DelaunayTriangulation.mem_circumdisks]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ((M.mem_triangulation_iff C).mp hT).choose
  · intro hO
    obtain ⟨T, ht⟩ := (triangulateCell hO (D.prescribed_noncrossing n C)).nonempty
    exact ⟨T, (M.mem_triangulateCell_iff C hO).mp ht⟩

theorem prescribed_triangle_in_cell (hO : O ∈ retainedDisks (M.sites n))
    (h : CyclicChord O (O.boundarySites (M.sites n)) a b) (he : s(a, b) ∈ D.prescribed n) :
    ∃ T ∈ (M.triangulation C n).triangles,
      T.circumdisk = O ∧ a ∈ T.vertices ∧ b ∈ T.vertices := by
  obtain ⟨T, ht, hab⟩ := triangulateCell_preserves hO (D.prescribed_noncrossing n C) h he
  obtain ⟨hT, ho⟩ := (M.mem_triangulateCell_iff C hO).mp ht
  exact ⟨T, hT, ho, hab⟩

theorem prescribed_adj {u v : M.sites n} (he : s(u.val, v.val) ∈ D.prescribed n) :
    (M.triangulation C n).graph.Adj u v := by
  obtain ⟨O, hO, h⟩ := M.prescribed_in_cell C he
  obtain ⟨T, hT, _, huv⟩ := M.prescribed_triangle_in_cell C hO h.cyclicChord he
  exact ⟨Subtype.coe_ne_coe.mp h.ne, T, hT, huv⟩

theorem chord_adj {j : ℕ} (hj : j ≤ n) :
    (M.triangulation C n).graph.Adj
      ⟨(D.chord j).1, (M.chord_mem hj).1⟩ ⟨(D.chord j).2, (M.chord_mem hj).2⟩ :=
  M.prescribed_adj C (D.chord_prescribed n hj)

variable {i : ℕ} {z : ℤ × ℤ}

theorem diagonal_mem_sites (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    ((D.square i).diagonal n z).1 ∈ M.sites n ∧ ((D.square i).diagonal n z).2 ∈ M.sites n := by
  have hs : ((D.square i).gridVertices n z : Set Pt) ⊆ (M.sites n : Set Pt) :=
    (M.gridDisk_boundarySites hi hd).symm.subset.trans inter_subset_left
  obtain ⟨ha, hb⟩ := (D.square i).diagonal_mem n z
  exact ⟨hs ha, hs hb⟩

theorem diagonal_adj (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    (M.triangulation C n).graph.Adj
      ⟨((D.square i).diagonal n z).1, (M.diagonal_mem_sites hi hd).1⟩
      ⟨((D.square i).diagonal n z).2, (M.diagonal_mem_sites hi hd).2⟩ :=
  M.prescribed_adj C (D.diagonal_prescribed n hi hd)

end DelaunayChains.MeshLimit.FiniteMesh
