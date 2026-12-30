module

public import Mathlib.Topology.Homeomorph.Lemmas

public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.ClosedPasting

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A B : Set X} {C D : Set Y} (e : A ≃ₜ C) (f : B ≃ₜ D)

open scoped Classical in
private def paste (x : ↥(A ∪ B)) : ↥(C ∪ D) :=
  if h : x.val ∈ A then inclusion subset_union_left (e ⟨x.val, h⟩)
  else inclusion subset_union_right (f ⟨x.val, x.property.resolve_left h⟩)

private theorem paste_left (p : A) :
    paste e f (inclusion subset_union_left p) = inclusion subset_union_left (e p) :=
  dite_eq_left p.property

variable (h : ∀ (p : A) (q : B), (e p).val = (f q).val ↔ p.val = q.val)

include h in
private theorem paste_right (q : B) :
    paste e f (inclusion subset_union_right q) = inclusion subset_union_right (f q) := by
  unfold paste
  split
  · exact Subtype.ext ((h _ q).mpr rfl)
  · rfl

include h in
private theorem continuous_paste (ha : IsClosed A) (hb : IsClosed B) :
    Continuous (paste e f) := by
  let v := (Subtype.val : ↥(A ∪ B) → X)
  have left : ContinuousOn (paste e f) (v ⁻¹' A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous (fun p : v ⁻¹' A => (⟨v p.val, p.property⟩ : A)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact ((continuous_inclusion subset_union_left).comp (e.continuous.comp hv)).congr
      fun p => (paste_left e f ⟨v p.val, p.property⟩).symm
  have right : ContinuousOn (paste e f) (v ⁻¹' B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous (fun q : v ⁻¹' B => (⟨v q.val, q.property⟩ : B)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact ((continuous_inclusion subset_union_right).comp (f.continuous.comp hv)).congr
      fun q => (paste_right e f h ⟨v q.val, q.property⟩).symm
  exact continuousOn_univ.mp ((left.union_of_isClosed right (ha.preimage continuous_subtypeVal)
    (hb.preimage continuous_subtypeVal)).mono fun x _ => x.property)

include h in
private theorem inverse_match (p : C) (q : D) :
    (e.symm p).val = (f.symm q).val ↔ p.val = q.val := by
  simpa only [Homeomorph.apply_symm_apply] using (h (e.symm p) (f.symm q)).symm

include h in
private theorem leftInverse : Function.LeftInverse (paste e.symm f.symm) (paste e f) := by
  rintro ⟨x, hx | hx⟩
  · change paste e.symm f.symm (paste e f (inclusion subset_union_left ⟨x, hx⟩)) = _
    rw [paste_left, paste_left, e.symm_apply_apply]
  · change paste e.symm f.symm (paste e f (inclusion subset_union_right ⟨x, hx⟩)) = _
    rw [paste_right e f h, paste_right _ _ (inverse_match e f h), f.symm_apply_apply]

variable (ha : IsClosed A) (hb : IsClosed B) (hc : IsClosed C) (hd : IsClosed D)

def homeomorph : ↥(A ∪ B) ≃ₜ ↥(C ∪ D) where
  toFun := paste e f
  invFun := paste e.symm f.symm
  left_inv := leftInverse e f h
  right_inv := leftInverse _ _ (inverse_match e f h)
  continuous_toFun := continuous_paste e f h ha hb
  continuous_invFun := continuous_paste _ _ (inverse_match e f h) hc hd

theorem homeomorph_left (p : A) :
    homeomorph e f h ha hb hc hd (inclusion subset_union_left p) =
      inclusion subset_union_left (e p) :=
  paste_left e f p

theorem homeomorph_right (q : B) :
    homeomorph e f h ha hb hc hd (inclusion subset_union_right q) =
      inclusion subset_union_right (f q) :=
  paste_right e f h q

end DelaunayDirect.DelaunayCompletion.ClosedPasting
