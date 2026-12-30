module

public import DelaunayDirect.DelaunayCompletion.ClosedPasting
public import DelaunayDirect.DelaunayCompletion.HalfDisk
public import DelaunayDirect.DelaunayCompletion.RadialExtension

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Set HalfDisk

variable {X : Type*} [TopologicalSpace X] {A B D : Set X}

structure BoundaryArcs (cut : unitInterval ≃ₜ A) (rim : unitInterval ≃ₜ B) : Prop where
  closed_cut : IsClosed A
  closed_rim : IsClosed B
  eq_iff : ∀ t u, (cut t).val = (rim u).val ↔ (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = 1)

namespace BoundaryArcs

variable {cut : unitInterval ≃ₜ A} {rim : unitInterval ≃ₜ B}

theorem of_inter [T2Space X] (h₀ : (cut 0).val = (rim 0).val)
    (h₁ : (cut 1).val = (rim 1).val) (hi : A ∩ B ⊆ {(cut 0).val, (cut 1).val}) :
    BoundaryArcs cut rim := by
  refine ⟨(isCompact_iff_compactSpace.mpr cut.compactSpace).isClosed,
    (isCompact_iff_compactSpace.mpr rim.compactSpace).isClosed, fun t u => ?_⟩
  constructor
  · intro he
    have h := hi (show (cut t).val ∈ A ∩ B from
      ⟨(cut t).property, he.symm ▸ (rim u).property⟩)
    rcases h with ht | ht
    · exact Or.inl ⟨cut.injective (Subtype.ext ht),
        rim.injective (Subtype.ext (he.symm.trans (ht.trans h₀)))⟩
    · exact Or.inr ⟨cut.injective (Subtype.ext ht),
        rim.injective (Subtype.ext (he.symm.trans (ht.trans h₁)))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h₀
    · exact h₁

theorem model (s : HalfDisk) : BoundaryArcs diameterParam s.semicircleParam :=
  ⟨isClosed_diameter, s.isClosed_semicircle, s.diameterParam_eq_semicircleParam_iff⟩

variable (h : BoundaryArcs cut rim)

include h in
theorem reverse : BoundaryArcs (unitInterval.symmHomeomorph.trans cut)
    (unitInterval.symmHomeomorph.trans rim) := by
  refine ⟨h.closed_cut, h.closed_rim, fun t u => ?_⟩
  simp only [Homeomorph.trans_apply, unitInterval.symmHomeomorph_apply, h.eq_iff,
    unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

private theorem mem_arc_iff (a : unitInterval ≃ₜ A) (x : X) :
    x ∈ A ↔ ∃ t, x = (a t).val := by
  constructor
  · intro hx
    exact ⟨a.symm ⟨x, hx⟩, by rw [a.apply_symm_apply]⟩
  · rintro ⟨t, rfl⟩
    exact (a t).property

include h in
theorem cut_mem_rim_iff (t : unitInterval) : (cut t).val ∈ B ↔ t = 0 ∨ t = 1 := by
  rw [mem_arc_iff rim]
  simp only [h.eq_iff, exists_or, exists_and_left, exists_eq, and_true]

include h in
theorem inter : A ∩ B = {(cut 0).val, (cut 1).val} := by
  refine Subset.antisymm ?_ (pair_subset
    ⟨(cut 0).property, (h.cut_mem_rim_iff 0).mpr (.inl rfl)⟩
    ⟨(cut 1).property, (h.cut_mem_rim_iff 1).mpr (.inr rfl)⟩)
  rintro x ⟨ha, hb⟩
  obtain ⟨t, rfl⟩ := (mem_arc_iff cut x).mp ha
  rcases (h.cut_mem_rim_iff t).mp hb with rfl | rfl <;> simp

def boundaryMap (s : HalfDisk) : ↥(A ∪ B) ≃ₜ ↥(diameter ∪ s.semicircle) :=
  ClosedPasting.homeomorph (cut.symm.trans diameterParam) (rim.symm.trans s.semicircleParam)
    (by
      intro p q
      simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] using
        ((model s).eq_iff (cut.symm p) (rim.symm q)).trans
          (h.eq_iff (cut.symm p) (rim.symm q)).symm)
    h.closed_cut h.closed_rim isClosed_diameter s.isClosed_semicircle

theorem boundaryMap_cut (s : HalfDisk) (t : unitInterval) :
    h.boundaryMap s (inclusion subset_union_left (cut t)) =
      inclusion subset_union_left (diameterParam t) := by
  rw [boundaryMap, ClosedPasting.homeomorph_left, Homeomorph.trans_apply, cut.symm_apply_apply]

theorem boundaryMap_rim (s : HalfDisk) (t : unitInterval) :
    h.boundaryMap s (inclusion subset_union_right (rim t)) =
      inclusion subset_union_right (s.semicircleParam t) := by
  rw [boundaryMap, ClosedPasting.homeomorph_right, Homeomorph.trans_apply, rim.symm_apply_apply]

variable (hd : IsDiskWithBoundary D (A ∪ B)) (s : HalfDisk)

def toHalfDisk : D ≃ₜ s.region := hd.extend s.disk (h.boundaryMap s)

theorem toHalfDisk_cut (t : unitInterval) :
    (h.toHalfDisk hd s (inclusion (subset_union_left.trans hd.boundary_subset) (cut t))).val =
      (diameterParam t).val := by
  change (hd.extend s.disk (h.boundaryMap s)
    (inclusion hd.boundary_subset (inclusion subset_union_left (cut t)))).val = _
  rw [IsDiskWithBoundary.extend_boundary, boundaryMap_cut]

theorem toHalfDisk_rim (t : unitInterval) :
    (h.toHalfDisk hd s (inclusion (subset_union_right.trans hd.boundary_subset) (rim t))).val =
      (s.semicircleParam t).val := by
  change (hd.extend s.disk (h.boundaryMap s)
    (inclusion hd.boundary_subset (inclusion subset_union_right (rim t)))).val = _
  rw [IsDiskWithBoundary.extend_boundary, boundaryMap_rim]

theorem toHalfDisk_eq_diameterParam_iff (p : D) (t : unitInterval) :
    (h.toHalfDisk hd s p).val = (diameterParam t).val ↔ p.val = (cut t).val := by
  rw [← h.toHalfDisk_cut hd s t, ← Subtype.ext_iff, (h.toHalfDisk hd s).injective.eq_iff,
    Subtype.ext_iff]

theorem toHalfDisk_eq_semicircleParam_iff (p : D) (t : unitInterval) :
    (h.toHalfDisk hd s p).val = (s.semicircleParam t).val ↔ p.val = (rim t).val := by
  rw [← h.toHalfDisk_rim hd s t, ← Subtype.ext_iff, (h.toHalfDisk hd s).injective.eq_iff,
    Subtype.ext_iff]

theorem toHalfDisk_mem_diameter_iff (p : D) :
    (h.toHalfDisk hd s p).val ∈ diameter ↔ p.val ∈ A := by
  rw [mem_arc_iff diameterParam, mem_arc_iff cut]
  exact exists_congr (h.toHalfDisk_eq_diameterParam_iff hd s p)

theorem toHalfDisk_mem_semicircle_iff (p : D) :
    (h.toHalfDisk hd s p).val ∈ s.semicircle ↔ p.val ∈ B := by
  rw [mem_arc_iff s.semicircleParam, mem_arc_iff rim]
  exact exists_congr (h.toHalfDisk_eq_semicircleParam_iff hd s p)

theorem toHalfDisk_mem_sphere_iff (p : D) :
    (h.toHalfDisk hd s p).val ∈ Metric.sphere (0 : Pt) 1 ↔ p.val ∈ B := by
  rw [← h.toHalfDisk_mem_semicircle_iff hd s p, semicircle, mem_inter_iff,
    and_iff_right (h.toHalfDisk hd s p).property]

theorem halves_eq_iff {Y : Type*} [TopologicalSpace Y] {A' B' E : Set Y}
    {cut' : unitInterval ≃ₜ A'} {rim' : unitInterval ≃ₜ B'} (k : BoundaryArcs cut' rim')
    (he : IsDiskWithBoundary E (A' ∪ B')) (p : D) (q : E) :
    (h.toHalfDisk hd upper p).val = (k.toHalfDisk he lower q).val ↔
      ∃ t, p.val = (cut t).val ∧ q.val = (cut' t).val := by
  constructor
  · intro hpq
    have hm : (h.toHalfDisk hd upper p).val ∈ diameter := by
      rw [← region_inter]
      exact ⟨(h.toHalfDisk hd upper p).property, hpq.symm ▸ (k.toHalfDisk he lower q).property⟩
    obtain ⟨t, ht⟩ := (mem_arc_iff diameterParam _).mp hm
    exact ⟨t, (h.toHalfDisk_eq_diameterParam_iff hd upper p t).mp ht,
      (k.toHalfDisk_eq_diameterParam_iff he lower q t).mp (hpq.symm.trans ht)⟩
  · rintro ⟨t, hp, hq⟩
    exact ((h.toHalfDisk_eq_diameterParam_iff hd upper p t).mpr hp).trans
      ((k.toHalfDisk_eq_diameterParam_iff he lower q t).mpr hq).symm

variable {B' E : Set X} {rim' : unitInterval ≃ₜ B'} (k : BoundaryArcs cut rim')
  (he : IsDiskWithBoundary E (A ∪ B'))

theorem agree_on_cut (x : A) :
    (h.toHalfDisk hd upper (inclusion (subset_union_left.trans hd.boundary_subset) x)).val =
      (k.toHalfDisk he lower (inclusion (subset_union_left.trans he.boundary_subset) x)).val := by
  obtain ⟨t, rfl⟩ := cut.surjective x
  rw [toHalfDisk_cut, toHalfDisk_cut]

theorem halves_eq_iff_of_inter (hi : D ∩ E = A) (p : D) (q : E) :
    (h.toHalfDisk hd upper p).val = (k.toHalfDisk he lower q).val ↔ p.val = q.val := by
  rw [h.halves_eq_iff hd k he p q]
  constructor
  · rintro ⟨t, hp, hq⟩
    exact hp.trans hq.symm
  · intro hpq
    have hm : p.val ∈ A := by
      rw [← hi]
      exact ⟨p.property, hpq.symm ▸ q.property⟩
    obtain ⟨t, ht⟩ := (mem_arc_iff cut _).mp hm
    exact ⟨t, ht, hpq.symm.trans ht⟩

end BoundaryArcs
end DelaunayDirect.DelaunayCompletion
