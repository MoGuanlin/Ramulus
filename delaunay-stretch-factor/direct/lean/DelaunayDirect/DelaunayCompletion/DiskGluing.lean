module

public import DelaunayDirect.DelaunayCompletion.BoundaryArcs

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Set Metric HalfDisk

variable {X : Type*} [TopologicalSpace X] {A B C D E : Set X}

namespace IsDiskWithBoundary

theorem isCompact (hd : IsDiskWithBoundary D B) : IsCompact D :=
  isCompact_iff_compactSpace.mpr hd.diskChart.symm.compactSpace

theorem isClosed [T2Space X] (hd : IsDiskWithBoundary D B) : IsClosed D :=
  hd.isCompact.isClosed

end IsDiskWithBoundary

namespace BoundaryArcs

variable {cut : unitInterval ≃ₜ A} {rim : unitInterval ≃ₜ B}
  (h : BoundaryArcs cut rim) (hd : IsDiskWithBoundary D (A ∪ B))
  {rim' : unitInterval ≃ₜ C} (k : BoundaryArcs cut rim')
  (he : IsDiskWithBoundary E (A ∪ C)) (hi : D ∩ E = A)

include h in
theorem cut_zero_eq_rim_zero : (cut 0).val = (rim 0).val :=
  (h.eq_iff 0 0).mpr (.inl ⟨rfl, rfl⟩)

include h in
theorem cut_one_eq_rim_one : (cut 1).val = (rim 1).val :=
  (h.eq_iff 1 1).mpr (.inr ⟨rfl, rfl⟩)

include h k in
theorem cut_mem_glued_boundary_iff (t : unitInterval) :
    (cut t).val ∈ B ∪ C ↔ t = 0 ∨ t = 1 := by
  rw [mem_union, h.cut_mem_rim_iff, k.cut_mem_rim_iff, or_self]

include h hd k he hi in
theorem rim_inter : B ∩ C = {(cut 0).val, (cut 1).val} := by
  have sub : B ∩ C ⊆ A := by
    rw [← hi]
    exact inter_subset_inter (subset_union_right.trans hd.boundary_subset)
      (subset_union_right.trans he.boundary_subset)
  exact Subset.antisymm ((subset_inter sub inter_subset_left).trans h.inter.subset)
    (subset_inter (h.inter.symm.subset.trans inter_subset_right)
      (k.inter.symm.subset.trans inter_subset_right))

include h k he hi in
theorem mem_glued_boundary_iff {x : X} (hx : x ∈ D) : x ∈ B ∪ C ↔ x ∈ B := by
  refine or_iff_left_of_imp fun hc => ?_
  have hm : x ∈ A ∩ C := ⟨hi.subset ⟨hx, he.boundary_subset (.inr hc)⟩, hc⟩
  rw [k.inter, ← h.inter] at hm
  exact hm.2

variable [T2Space X]

include h hd k he hi in
theorem gluedArcs : BoundaryArcs rim rim' := by
  refine of_inter (h.cut_zero_eq_rim_zero.symm.trans k.cut_zero_eq_rim_zero)
    (h.cut_one_eq_rim_one.symm.trans k.cut_one_eq_rim_one) ?_
  rw [h.rim_inter hd k he hi, h.cut_zero_eq_rim_zero, h.cut_one_eq_rim_one]

def gluedChart : ↥(D ∪ E) ≃ₜ closedBall (0 : Pt) 1 :=
  (ClosedPasting.homeomorph (h.toHalfDisk hd upper) (k.toHalfDisk he lower)
    (h.halves_eq_iff_of_inter hd k he hi) hd.isClosed he.isClosed
    upper.isClosed_region lower.isClosed_region).trans (Homeomorph.setCongr region_union)

theorem gluedChart_left (p : D) :
    (h.gluedChart hd k he hi (inclusion subset_union_left p)).val =
      (h.toHalfDisk hd upper p).val := by
  rw [gluedChart, Homeomorph.trans_apply, ClosedPasting.homeomorph_left]
  rfl

theorem gluedChart_right (q : E) :
    (h.gluedChart hd k he hi (inclusion subset_union_right q)).val =
      (k.toHalfDisk he lower q).val := by
  rw [gluedChart, Homeomorph.trans_apply, ClosedPasting.homeomorph_right]
  rfl

theorem gluedChart_cut (t : unitInterval) :
    (h.gluedChart hd k he hi (inclusion subset_union_left
      (inclusion (subset_union_left.trans hd.boundary_subset) (cut t)))).val =
      (diameterParam t).val := by
  rw [gluedChart_left, toHalfDisk_cut]

theorem gluedChart_rim_left (t : unitInterval) :
    (h.gluedChart hd k he hi (inclusion subset_union_left
      (inclusion (subset_union_right.trans hd.boundary_subset) (rim t)))).val =
      (upper.semicircleParam t).val := by
  rw [gluedChart_left, toHalfDisk_rim]

theorem gluedChart_rim_right (t : unitInterval) :
    (h.gluedChart hd k he hi (inclusion subset_union_right
      (inclusion (subset_union_right.trans he.boundary_subset) (rim' t)))).val =
      (lower.semicircleParam t).val := by
  rw [gluedChart_right, toHalfDisk_rim]

theorem gluedChart_mem_diameter_iff (p : ↥(D ∪ E)) :
    (h.gluedChart hd k he hi p).val ∈ diameter ↔ p.val ∈ A := by
  rcases p with ⟨x, hx | hx⟩
  · change (h.gluedChart hd k he hi (inclusion subset_union_left ⟨x, hx⟩)).val ∈ diameter ↔ _
    rw [gluedChart_left, toHalfDisk_mem_diameter_iff]
  · change (h.gluedChart hd k he hi (inclusion subset_union_right ⟨x, hx⟩)).val ∈ diameter ↔ _
    rw [gluedChart_right, toHalfDisk_mem_diameter_iff]

theorem gluedChart_mem_sphere_iff (p : ↥(D ∪ E)) :
    (h.gluedChart hd k he hi p).val ∈ sphere (0 : Pt) 1 ↔ p.val ∈ B ∪ C := by
  rcases p with ⟨x, hx | hx⟩
  · change (h.gluedChart hd k he hi (inclusion subset_union_left ⟨x, hx⟩)).val ∈ _ ↔ x ∈ B ∪ C
    rw [gluedChart_left, toHalfDisk_mem_sphere_iff, h.mem_glued_boundary_iff k he hi hx]
  · change (h.gluedChart hd k he hi (inclusion subset_union_right ⟨x, hx⟩)).val ∈ _ ↔ x ∈ B ∪ C
    rw [gluedChart_right, toHalfDisk_mem_sphere_iff, union_comm B C,
      k.mem_glued_boundary_iff h hd ((inter_comm E D).trans hi) hx]

theorem gluedChart_cut_mem_ball_iff (t : unitInterval) :
    (h.gluedChart hd k he hi (inclusion subset_union_left
      (inclusion (subset_union_left.trans hd.boundary_subset) (cut t)))).val ∈
      ball (0 : Pt) 1 ↔ t ≠ 0 ∧ t ≠ 1 := by
  rw [← closedBall_sdiff_sphere, mem_sdiff, and_iff_right (Subtype.property _),
    gluedChart_mem_sphere_iff]
  change (cut t).val ∉ B ∪ C ↔ _
  rw [h.cut_mem_glued_boundary_iff k, not_or]

include h hd k he hi in
theorem glue : IsDiskWithBoundary (D ∪ E) (B ∪ C) :=
  ⟨union_subset_union (subset_union_right.trans hd.boundary_subset)
      (subset_union_right.trans he.boundary_subset),
    h.gluedChart hd k he hi, h.gluedChart_mem_sphere_iff hd k he hi⟩

end BoundaryArcs
end DelaunayDirect.DelaunayCompletion
