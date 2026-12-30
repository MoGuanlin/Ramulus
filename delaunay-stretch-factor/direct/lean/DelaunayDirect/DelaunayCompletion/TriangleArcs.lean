module

public import DelaunayDirect.DelaunayCompletion.ArcJoin
public import DelaunayDirect.DelaunayCompletion.DiskGluing
public import DelaunayDirect.DelaunayCompletion.TriangleDisk

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

variable {ι : Type*} [DecidableEq ι] {x y z : ι}

theorem consecutive_inter (z : ι) (hxy : x ≠ y) :
    segment ℝ (basisVertex x) (basisVertex z) ∩ segment ℝ (basisVertex z) (basisVertex y) =
      {basisVertex z} := by
  rw [← simplex_pair, ← simplex_pair, simplex_inter, ← simplex_singleton]
  congr 1
  ext i
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  grind

def twoSides (x z y : ι) : Set (ι → ℝ) :=
  segment ℝ (basisVertex x) (basisVertex z) ∪ segment ℝ (basisVertex z) (basisVertex y)

theorem edge_inter_twoSides (hxz : x ≠ z) (hyz : y ≠ z) :
    segment ℝ (basisVertex x) (basisVertex y) ∩ twoSides x z y =
      {basisVertex x, basisVertex y} := by
  rw [twoSides, Set.inter_union_distrib_left, segment_symm ℝ (basisVertex x) (basisVertex y),
    consecutive_inter x hyz, Set.inter_comm, consecutive_inter y hxz.symm, Set.singleton_union]

theorem triangleSides_attach (x y z : ι) :
    triangleSides y x z = segment ℝ (basisVertex x) (basisVertex y) ∪ twoSides x z y := by
  rw [triangleSides, segment_symm ℝ (basisVertex y) (basisVertex x), Set.union_assoc, twoSides]

section
variable (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)

def twoSideParam : unitInterval ≃ₜ twoSides x z y :=
  ArcJoin.param (edgeParam hxz) (edgeParam hyz.symm) (by simp)
    (by rw [edgeParam_one, consecutive_inter z hxy])

theorem twoSideParam_apply (t : unitInterval) :
    (twoSideParam hxy hxz hyz t).val =
      ((Path.segment (basisVertex x) (basisVertex z)).trans
        (Path.segment (basisVertex z) (basisVertex y))) t := rfl

theorem twoSideParam_left {s t : unitInterval} (ht : 2 * (s : ℝ) = t) :
    (twoSideParam hxy hxz hyz s).val = (edgeParam hxz t).val := by
  unfold twoSideParam twoSides
  rw [ArcJoin.param_left _ _ _ _ ht]

theorem twoSideParam_right {s t : unitInterval} (ht : 2 * (s : ℝ) - 1 = t) :
    (twoSideParam hxy hxz hyz s).val = (edgeParam hyz.symm t).val := by
  unfold twoSideParam twoSides
  rw [ArcJoin.param_right _ _ _ _ ht]

@[simp] theorem twoSideParam_zero : (twoSideParam hxy hxz hyz 0).val = basisVertex x := by
  rw [twoSideParam_apply, Path.source]

@[simp] theorem twoSideParam_half :
    (twoSideParam hxy hxz hyz unitInterval.half).val = basisVertex z := by
  rw [twoSideParam_left hxy hxz hyz (t := 1) (by simp), edgeParam_one]

@[simp] theorem twoSideParam_one : (twoSideParam hxy hxz hyz 1).val = basisVertex y := by
  rw [twoSideParam_apply, Path.target]

theorem twoSideParam_reverse (t : unitInterval) :
    (twoSideParam hxy.symm hyz hxz t).val =
      (twoSideParam hxy hxz hyz (unitInterval.symm t)).val := by
  rw [twoSideParam_apply, twoSideParam_apply]
  change _ = ((Path.segment (basisVertex x) (basisVertex z)).trans
    (Path.segment (basisVertex z) (basisVertex y))).symm t
  rw [Path.trans_symm, Path.segment_symm, Path.segment_symm]

theorem triangle_boundaryArcs :
    BoundaryArcs (edgeParam hxy) (twoSideParam hxy hxz hyz) := by
  apply BoundaryArcs.of_inter
  · simp
  · simp
  · rw [edge_inter_twoSides hxz hyz, edgeParam_zero, edgeParam_one]

theorem reversed_cut_eq_twoSideParam_iff (s t : unitInterval) :
    (edgeParam hxy.symm s).val = (twoSideParam hxy hxz hyz t).val ↔
      (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  rw [edgeParam_reverse hxy, (triangle_boundaryArcs hxy hxz hyz).eq_iff,
    unitInterval.symm_eq_zero, unitInterval.symm_eq_one]

end

namespace Attachment

variable {F : Finset (ι × ι × ι)} {B : Set (ι → ℝ)} {rim : unitInterval ≃ₜ B}
  (a : Attachment F x y z)

include a in
theorem triangle_disk_cut :
    IsDiskWithBoundary (realization {(y, x, z)})
      (segment ℝ (basisVertex x) (basisVertex y) ∪ twoSides x z y) := by
  rw [← triangleSides_attach]
  exact a.triangle_disk

theorem triangle_arcs :
    BoundaryArcs (edgeParam a.exposed.ne)
      (twoSideParam a.exposed.ne a.distinct.2.1 a.distinct.2.2) :=
  triangle_boundaryArcs _ _ _

variable (h : BoundaryArcs (edgeParam a.exposed.ne) rim)
  (hd : IsDiskWithBoundary (realization F) (segment ℝ (basisVertex x) (basisVertex y) ∪ B))

include h in
theorem cut_mem_boundary_iff (t : unitInterval) :
    (edgeParam a.exposed.ne t).val ∈ B ∪ twoSides x z y ↔ t = 0 ∨ t = 1 :=
  h.cut_mem_glued_boundary_iff a.triangle_arcs t

include h in
theorem old_mem_boundary_iff {w : ι → ℝ} (hw : w ∈ realization F) :
    w ∈ B ∪ twoSides x z y ↔ w ∈ B :=
  h.mem_glued_boundary_iff a.triangle_arcs a.triangle_disk_cut a.realization_inter hw

include h hd

theorem arcs_insert :
    BoundaryArcs rim (twoSideParam a.exposed.ne a.distinct.2.1 a.distinct.2.2) :=
  h.gluedArcs hd a.triangle_arcs a.triangle_disk_cut a.realization_inter

theorem rim_inter_twoSides : B ∩ twoSides x z y = {basisVertex x, basisVertex y} := by
  rw [h.rim_inter hd a.triangle_arcs a.triangle_disk_cut a.realization_inter,
    edgeParam_zero, edgeParam_one]

theorem disk_insert :
    IsDiskWithBoundary (realization (insert (y, x, z) F)) (B ∪ twoSides x z y) := by
  rw [realization_insert]
  exact h.glue hd a.triangle_arcs a.triangle_disk_cut a.realization_inter

end Attachment
end DelaunayDirect.DelaunayCompletion.IndexedFaces
