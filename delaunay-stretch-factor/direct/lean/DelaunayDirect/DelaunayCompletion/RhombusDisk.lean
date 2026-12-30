module

public import DelaunayDirect.DelaunayCompletion.RhombusAttachment

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {x y z w : ι}

theorem twoSides_inter_twoSides (hxy : x ≠ y) (hzy : z ≠ y) (hyw : y ≠ w) :
    twoSides x y z ∩ twoSides x w z = {basisVertex x, basisVertex z} := by
  have sub (i : ι) : twoSides x i z ⊆ simplex {x, i, z} := by
    rw [twoSides, ← simplex_pair, ← simplex_pair, Set.union_subset_iff]
    exact ⟨simplex_mono (by simp [Finset.insert_subset_iff]), simplex_mono (by simp)⟩
  have common : ({x, y, z} : Finset ι) ∩ {x, w, z} = {x, z} := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hs := Set.inter_subset_inter (sub y) (sub w)
  rw [simplex_inter, common, simplex_pair] at hs
  refine Set.Subset.antisymm ((Set.subset_inter hs Set.inter_subset_left).trans
    (edge_inter_twoSides hxy hzy).subset) ?_
  exact Set.pair_subset ⟨.inl (left_mem_segment ℝ _ _), .inl (left_mem_segment ℝ _ _)⟩
    ⟨.inr (right_mem_segment ℝ _ _), .inr (right_mem_segment ℝ _ _)⟩

namespace RhombusAttachment

theorem regroup_sides (x y z w : ι) :
    twoSides y x w ∪ twoSides y z w = twoSides x y z ∪ twoSides x w z := by
  unfold twoSides
  rw [segment_symm ℝ (basisVertex y) (basisVertex x),
    segment_symm ℝ (basisVertex z) (basisVertex w)]
  ac_rfl

variable (a : RhombusAttachment F x y z w)
include a

theorem first_disk :
    IsDiskWithBoundary (realization {(x, w, y)})
      (segment ℝ (basisVertex y) (basisVertex w) ∪ twoSides y x w) := by
  convert triangle_disk a.fresh_ne.1 a.first.ne a.fresh_ne.2.1.symm using 1
  rw [triangleSides, twoSides, segment_symm ℝ (basisVertex w) (basisVertex y)]
  ac_rfl

theorem second_disk :
    IsDiskWithBoundary (realization {(w, z, y)})
      (segment ℝ (basisVertex y) (basisVertex w) ∪ twoSides y z w) := by
  convert triangle_disk a.fresh_ne.2.2.symm a.fresh_ne.2.1.symm a.second.ne.symm using 1
  rw [triangleSides, twoSides, segment_symm ℝ (basisVertex w) (basisVertex z),
    segment_symm ℝ (basisVertex z) (basisVertex y)]
  ac_rfl

theorem first_arcs :
    BoundaryArcs (edgeParam a.fresh_ne.2.1)
      (twoSideParam a.fresh_ne.2.1 a.first.ne.symm a.fresh_ne.1.symm) :=
  triangle_boundaryArcs _ _ _

theorem second_arcs :
    BoundaryArcs (edgeParam a.fresh_ne.2.1)
      (twoSideParam a.fresh_ne.2.1 a.second.ne a.fresh_ne.2.2.symm) :=
  triangle_boundaryArcs _ _ _

theorem faces_disk :
    IsDiskWithBoundary (realization (faces x y z w)) (twoSides x y z ∪ twoSides x w z) := by
  rw [← regroup_sides, faces, ← Finset.singleton_union, realization_union]
  exact a.first_arcs.glue a.first_disk a.second_arcs a.second_disk a.realization_inter_diagonal

theorem diagonal_mem_boundary_iff (t : unitInterval) :
    (edgeParam a.fresh_ne.2.1 t).val ∈ twoSides x y z ∪ twoSides x w z ↔ t = 0 ∨ t = 1 := by
  rw [← regroup_sides]
  exact a.first_arcs.cut_mem_glued_boundary_iff a.second_arcs t

theorem faces_arcs :
    BoundaryArcs (twoSideParam a.ends_ne a.first.ne a.second.ne.symm)
      (twoSideParam a.ends_ne a.fresh_ne.1 a.fresh_ne.2.2) := by
  apply BoundaryArcs.of_inter
  · simp
  · simp
  · rw [twoSideParam_zero, twoSideParam_one,
      twoSides_inter_twoSides a.first.ne a.second.ne.symm a.fresh_ne.2.1]

theorem sideRealization_faces :
    sideRealization (Exposed (faces x y z w)) = twoSides x y z ∪ twoSides x w z := by
  ext p
  simp only [sideRealization, Set.mem_ofPred_eq, a.exposed_faces_iff, twoSides, Set.mem_union,
    or_and_right, and_assoc, exists_or, exists_and_left, exists_eq_left,
    segment_symm ℝ (basisVertex y) (basisVertex x),
    segment_symm ℝ (basisVertex z) (basisVertex y), or_assoc]

variable {B : Set (ι → ℝ)} {rim : unitInterval ≃ₜ B}
  (h : BoundaryArcs (twoSideParam a.ends_ne a.first.ne a.second.ne.symm) rim)
  (hd : IsDiskWithBoundary (realization F) (twoSides x y z ∪ B))

include h

theorem cut_mem_boundary_iff (t : unitInterval) :
    (twoSideParam a.ends_ne a.first.ne a.second.ne.symm t).val ∈ B ∪ twoSides x w z ↔
      t = 0 ∨ t = 1 :=
  h.cut_mem_glued_boundary_iff a.faces_arcs t

theorem cut_inter_boundary :
    twoSides x y z ∩ (B ∪ twoSides x w z) = {basisVertex x, basisVertex z} := by
  rw [Set.inter_union_distrib_left, h.inter, a.faces_arcs.inter, Set.union_self,
    twoSideParam_zero, twoSideParam_one]

theorem middle_notMem_boundary : basisVertex y ∉ B ∪ twoSides x w z := by
  rw [← twoSideParam_half a.ends_ne a.first.ne a.second.ne.symm, a.cut_mem_boundary_iff h,
    ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one]
  norm_num

theorem old_mem_boundary_iff {p : ι → ℝ} (hp : p ∈ realization F) :
    p ∈ B ∪ twoSides x w z ↔ p ∈ B :=
  h.mem_glued_boundary_iff a.faces_arcs a.faces_disk a.realization_inter_faces hp

include hd

theorem arcs_union_faces :
    BoundaryArcs rim (twoSideParam a.ends_ne a.fresh_ne.1 a.fresh_ne.2.2) :=
  h.gluedArcs hd a.faces_arcs a.faces_disk a.realization_inter_faces

theorem rim_inter_twoSides : B ∩ twoSides x w z = {basisVertex x, basisVertex z} := by
  rw [h.rim_inter hd a.faces_arcs a.faces_disk a.realization_inter_faces,
    twoSideParam_zero, twoSideParam_one]

theorem faces_mem_boundary_iff {p : ι → ℝ} (hp : p ∈ realization (faces x y z w)) :
    p ∈ B ∪ twoSides x w z ↔ p ∈ twoSides x w z := by
  rw [Set.union_comm]
  exact a.faces_arcs.mem_glued_boundary_iff h hd
    ((Set.inter_comm _ _).trans a.realization_inter_faces) hp

theorem diagonal_mem_union_boundary_iff (t : unitInterval) :
    (edgeParam a.fresh_ne.2.1 t).val ∈ B ∪ twoSides x w z ↔ t = 1 := by
  have hp := a.realization_inter_diagonal.symm.subset (edgeParam a.fresh_ne.2.1 t).property
  have hf : (edgeParam a.fresh_ne.2.1 t).val ∈ realization (faces x y z w) := by
    rw [faces, ← Finset.singleton_union, realization_union]
    exact .inl hp.1
  constructor
  · intro ht
    have hw := (a.faces_mem_boundary_iff h hd hf).mp ht
    rcases (a.diagonal_mem_boundary_iff t).mp (.inr hw) with rfl | he
    · rw [edgeParam_zero] at ht
      exact (a.middle_notMem_boundary h ht).elim
    · exact he
  · rintro rfl
    rw [edgeParam_one]
    exact .inr (.inl (right_mem_segment ℝ _ _))

theorem disk_union_faces :
    IsDiskWithBoundary (realization (F ∪ faces x y z w)) (B ∪ twoSides x w z) := by
  rw [realization_union]
  exact h.glue hd a.faces_arcs a.faces_disk a.realization_inter_faces

theorem disk_union_faces_exposed
    (hrim : B = sideRealization (fun i j =>
      Exposed F i j ∧ (i, j) ≠ (x, y) ∧ (i, j) ≠ (y, z))) :
    IsDiskWithBoundary (realization (F ∪ faces x y z w))
      (sideRealization (Exposed (F ∪ faces x y z w))) := by
  rw [a.sideRealization_union_faces, ← hrim]
  exact a.disk_union_faces h hd

end RhombusAttachment
end DelaunayDirect.DelaunayCompletion.IndexedFaces
