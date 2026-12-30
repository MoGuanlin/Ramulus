module

public import DelaunayDirect.DelaunayCompletion.TriangleArcs

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

namespace IndexedFaces

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)}
  {x y z : ι} {B : Set (ι → ℝ)}

@[simp] theorem basisVertex_mem_segment :
    basisVertex z ∈ segment ℝ (basisVertex x) (basisVertex y) ↔ z = x ∨ z = y := by
  rw [← simplex_pair, basisVertex_mem_simplex, Finset.mem_insert, Finset.mem_singleton]

structure DiskAtEdge (F : Finset (ι × ι × ι)) (x y : ι) (B : Set (ι → ℝ)) where
  exposed : Exposed F x y
  rim : unitInterval ≃ₜ B
  arcs : BoundaryArcs (edgeParam exposed.ne) rim
  disk : IsDiskWithBoundary (realization F) (segment ℝ (basisVertex x) (basisVertex y) ∪ B)

namespace DiskAtEdge

variable (d : DiskAtEdge F x y B)

@[simp] theorem rim_zero : (d.rim 0).val = basisVertex x :=
  d.arcs.cut_zero_eq_rim_zero.symm.trans (edgeParam_zero _)

@[simp] theorem rim_one : (d.rim 1).val = basisVertex y :=
  d.arcs.cut_one_eq_rim_one.symm.trans (edgeParam_one _)

variable (a : Attachment F x y z)

include d a in
theorem first_inter_rim :
    segment ℝ (basisVertex x) (basisVertex z) ∩ B = {basisVertex x} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨left_mem_segment ℝ _ _, d.rim_zero ▸ (d.rim 0).property⟩, ?_⟩
  rintro w ⟨hs, hb⟩
  rcases (a.rim_inter_twoSides d.arcs d.disk).subset ⟨hb, .inl hs⟩ with rfl | rfl
  · rfl
  · simp [a.exposed.ne.symm, a.distinct.2.2] at hs

include d a in
theorem rim_inter_second :
    B ∩ segment ℝ (basisVertex z) (basisVertex y) = {basisVertex y} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨d.rim_one ▸ (d.rim 1).property, right_mem_segment ℝ _ _⟩, ?_⟩
  rintro w ⟨hb, hs⟩
  rcases (a.rim_inter_twoSides d.arcs d.disk).subset ⟨hb, .inr hs⟩ with rfl | rfl
  · simp [a.distinct.2.1, a.exposed.ne] at hs
  · rfl

def cutFirst : DiskAtEdge (insert (y, x, z) F) x z
    (B ∪ segment ℝ (basisVertex y) (basisVertex z)) where
  exposed := a.new_sides.1
  rim := ArcJoin.param d.rim (edgeParam a.distinct.2.2) (by simp) (by
    rw [rim_one, segment_symm ℝ (basisVertex y) (basisVertex z), d.rim_inter_second a])
  arcs := by
    apply BoundaryArcs.of_inter
    · simp
    · simp
    · rw [Set.inter_union_distrib_left, d.first_inter_rim a,
        segment_symm ℝ (basisVertex y) (basisVertex z), consecutive_inter z a.exposed.ne,
        Set.singleton_union, edgeParam_zero, edgeParam_one]
  disk := by
    rw [segment_symm ℝ (basisVertex y) (basisVertex z), Set.union_left_comm]
    exact a.disk_insert d.arcs d.disk

def cutSecond : DiskAtEdge (insert (y, x, z) F) z y
    (segment ℝ (basisVertex z) (basisVertex x) ∪ B) where
  exposed := a.new_sides.2
  rim := ArcJoin.param (edgeParam a.distinct.2.1.symm) d.rim (by simp) (by
    rw [edgeParam_one, segment_symm ℝ (basisVertex z) (basisVertex x), d.first_inter_rim a])
  arcs := by
    apply BoundaryArcs.of_inter
    · simp
    · simp
    · rw [Set.inter_comm, Set.union_inter_distrib_right,
        segment_symm ℝ (basisVertex z) (basisVertex x), consecutive_inter z a.exposed.ne,
        d.rim_inter_second a, Set.singleton_union, edgeParam_zero, edgeParam_one]
  disk := by
    rw [segment_symm ℝ (basisVertex z) (basisVertex x), Set.union_comm, Set.union_comm _ B,
      Set.union_assoc]
    exact a.disk_insert d.arcs d.disk

variable {s t : unitInterval}

theorem cutFirst_left (ht : 2 * (s : ℝ) = t) :
    ((d.cutFirst a).rim s).val = (d.rim t).val := by
  simp only [cutFirst, ArcJoin.param_left _ _ _ _ ht]

theorem cutFirst_right (ht : 2 * (s : ℝ) - 1 = t) :
    ((d.cutFirst a).rim s).val = (edgeParam a.distinct.2.2 t).val := by
  simp only [cutFirst, ArcJoin.param_right _ _ _ _ ht]

@[simp] theorem cutFirst_half :
    ((d.cutFirst a).rim unitInterval.half).val = basisVertex y := by
  simp [cutFirst]

theorem cutSecond_left (ht : 2 * (s : ℝ) = t) :
    ((d.cutSecond a).rim s).val = (edgeParam a.distinct.2.1.symm t).val := by
  simp only [cutSecond, ArcJoin.param_left _ _ _ _ ht]

theorem cutSecond_right (ht : 2 * (s : ℝ) - 1 = t) :
    ((d.cutSecond a).rim s).val = (d.rim t).val := by
  simp only [cutSecond, ArcJoin.param_right _ _ _ _ ht]

@[simp] theorem cutSecond_half :
    ((d.cutSecond a).rim unitInterval.half).val = basisVertex x := by
  simp [cutSecond]

end DiskAtEdge

theorem triangleSides_second (x y z : ι) :
    triangleSides z x y = segment ℝ (basisVertex x) (basisVertex y) ∪ twoSides x z y := by
  rw [triangleSides, twoSides, segment_symm ℝ (basisVertex z) (basisVertex x),
    segment_symm ℝ (basisVertex y) (basisVertex z), Set.union_assoc, Set.union_left_comm]

end IndexedFaces

namespace CapIndex
open IndexedFaces

variable {m : ℕ} (hm : 0 < m)

def apexArc : DiskAtEdge (through m 1) (bSlot m 1) (aSlot m 1)
    (twoSides (bSlot m 1) m (aSlot m 1)) where
  exposed := (apex_stage hm).exposed
  rim := twoSideParam (apex_stage hm).exposed.ne (Nat.succ_ne_self m) (Nat.sub_lt hm Nat.one_pos).ne
  arcs := triangle_boundaryArcs _ _ _
  disk := by
    rw [← triangleSides_second]
    exact apex_disk hm

@[simp] theorem apexArc_half : ((apexArc hm).rim unitInterval.half).val = basisVertex m :=
  twoSideParam_half (apex_stage hm).exposed.ne (Nat.succ_ne_self m) (Nat.sub_lt hm Nat.one_pos).ne

end CapIndex
end DelaunayDirect.DelaunayCompletion
