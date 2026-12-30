module

public import DelaunayStretch.LowerBound.EarExtrema
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.Disk
open Set
attribute [local instance] LinearOrder.toCircularOrder

variable {O : Disk} {T : Finset Pt} {a b p v q : Pt} {f : Pt → ℝ}

theorem ClockwiseNext.chordSide_nonpos_of_mem_face (hpq : O.ClockwiseNext T p q)
    (ha : a ∈ O.face T) : chordSide p q a ≤ 0 := by
  have h := (clockwiseNext_iff_chordSide.mp hpq).2.2.2
  exact convexHull_min (fun x hx => h x hx)
    (Convex.affine_preimage (chordSide p q) (convex_Iic 0)) ha

theorem ClockwiseNext.chordSide_pos_middle (hpv : O.ClockwiseNext T p v)
    (hvq : O.ClockwiseNext T v q) (hpq : p ≠ q) : 0 < chordSide p q v :=
  (chordSide_pos_iff hpv.left_mem.2 hvq.right_mem.2 hpv.right_mem.2).mpr
    (hpv.sbtw_of_mem hvq.right_mem hpq.symm hvq.ne.symm)

theorem ClockwiseNext.segment_inter_diagonal_nonempty (hpv : O.ClockwiseNext T p v)
    (hvq : O.ClockwiseNext T v q) (hpq : p ≠ q) (ha : a ∈ O.face (T.erase v)) :
    (segment ℝ a v ∩ segment ℝ p q).Nonempty := by
  have h₁ := (hpv.erase_middle hvq hpq).chordSide_nonpos_of_mem_face ha
  have h₂ := hpv.chordSide_pos_middle hvq hpq
  have hz : 0 ∈ chordSide p q '' segment ℝ a v := by
    rw [image_segment, segment_eq_Icc (h₁.trans h₂.le)]
    exact ⟨h₁, h₂.le⟩
  obtain ⟨z, hseg, hzero⟩ := hz
  have hd : z ∈ O.closedDisk := (convex_closedBall O.center O.radius).segment_subset
    (O.face_subset_closedDisk _ ha) (Metric.sphere_subset_closedBall hpv.right_mem.2) hseg
  exact ⟨z, hseg, mem_segment_of_chordSide_eq_zero hpv.left_mem.2 hvq.right_mem.2 hpq hd hzero⟩

theorem ClockwiseNext.dist_add_dist_le_crossing (hpv : O.ClockwiseNext T p v)
    (hvq : O.ClockwiseNext T v q) (hpq : p ≠ q) (ha : a ∈ O.boundarySites T) (hav : a ≠ v) :
    dist a q + dist p v ≤ dist a v + dist p q := by
  have ha' : a ∈ O.face (T.erase v) :=
    O.boundarySites_subset_face _ ⟨Finset.mem_erase.mpr ⟨hav, ha.1⟩, ha.2⟩
  obtain ⟨z, hz₁, hz₂⟩ := hpv.segment_inter_diagonal_nonempty hvq hpq ha'
  linarith only [dist_add_dist_of_mem_segment hz₁, dist_add_dist_of_mem_segment hz₂,
    dist_triangle a z q, dist_triangle p z v]

theorem ClockwiseNext.induction_from (hvq : O.ClockwiseNext T v q)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 2 ≤ T.card) (ha : a ∈ T) (hqa : q ≠ a)
    {P : Pt → Pt → Prop} (start : ∀ ⦃w⦄, O.ClockwiseNext T a w → P a w)
    (step : ∀ ⦃p v q⦄, O.ClockwiseNext T p v → O.ClockwiseNext T v q →
      v ≠ a → q ≠ a → P p v → P v q) : P v q := by
  have hwf := T.wellFoundedOn (r := InvImage (· < ·) (O.clockwiseGap a))
  refine hwf.induction (P := fun q => q ≠ a → ∀ v, O.ClockwiseNext T v q → P v q)
    hvq.right_mem.1 ?_ hqa v hvq
  intro q _ ih hqa v hvq
  rcases eq_or_ne v a with rfl | hva
  · exact start hvq
  obtain ⟨p, hpv, _⟩ := existsUnique_clockwisePrev hT hc hvq.left_mem.1
  have hlt := clockwiseGap_lt_of_sbtw hvq.left_mem.2 hvq.right_mem.2
    (hvq.sbtw_of_mem ⟨ha, hT ha⟩ hva.symm hqa.symm).cyclic_right
  exact step hpv hvq hva hqa (ih v hvq.left_mem.1 hlt hva p hpv)

theorem ClockwiseNext.label_lt_of_no_internal_extrema (hba : O.ClockwiseNext T b a)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 3 ≤ T.card) (hmin : IsMinOn f (T : Set Pt) a)
    (he : ∀ w, O.WeakExtremum T f w → w = a ∨ w = b)
    (hvq : O.ClockwiseNext T v q) (hqa : q ≠ a) : f v < f q := by
  have hint {w} (hwa : w ≠ a) (hwb : w ≠ b) : ¬O.WeakExtremum T f w :=
    fun h => (he w h).elim hwa hwb
  refine hvq.induction_from hT (by omega) hba.right_mem.1 hqa
    (P := fun p q => f p < f q) ?_ ?_
  · intro w haw
    obtain ⟨z, hwz, _⟩ := existsUnique_clockwiseNext hT (by omega) haw.right_mem.1
    have hs := (not_weakExtremum_iff haw hwz).mp
      (hint haw.ne.symm (hba.ne_of_next haw hT hc).symm)
    have hle := isMinOn_iff.mp hmin w haw.right_mem.1
    exact (hs.resolve_right fun h => hle.not_gt h.2).1
  · intro p v q hpv hvq hva hqa ih
    have hvb : v ≠ b := by rintro rfl; exact hqa (hvq.unique hba)
    have hs := (not_weakExtremum_iff hpv hvq).mp (hint hva hvb)
    exact (hs.resolve_right fun h => ih.not_gt h.2).2

theorem ClockwiseNext.dist_lt_sub_of_ineligible (hpv : O.ClockwiseNext T p v)
    (hvq : O.ClockwiseNext T v q) (hc : 4 ≤ T.card) (hlt : f p < f q)
    (hi : ¬O.EligibleEar T f v) : dist p q < f q - f p := by
  rw [eligibleEar_iff hc hpv hvq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hi
  exact lt_of_not_ge hi

theorem SideBounds.exists_eligibleEar_of_increasing (hf : O.SideBounds T f)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card) (hba : O.ClockwiseNext T b a)
    (hinc : ∀ ⦃p q⦄, O.ClockwiseNext T p q → q ≠ a → f p < f q) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ O.EligibleEar T f v := by
  by_contra! hno
  have hchord {v q : Pt} (hvq : O.ClockwiseNext T v q) (hqa : q ≠ a) :
      v ≠ a → dist a q < f q - f a := by
    refine hvq.induction_from hT (by omega) hba.right_mem.1 hqa
      (P := fun v q => v ≠ a → dist a q < f q - f a)
      (fun _ _ h => (h rfl).elim) ?_
    intro p v q hpv hvq hva hqa ih _
    have hvb : v ≠ b := by rintro rfl; exact hqa (hvq.unique hba)
    have hd := hpv.dist_lt_sub_of_ineligible hvq hc
      ((hinc hpv hva).trans (hinc hvq hqa)) (hno v hva hvb)
    rcases eq_or_ne p a with rfl | hpa
    · exact hd
    have hside := (abs_sub_le_iff.mp (hf hpv.isFaceEdge)).2
    have hcross := hpv.dist_add_dist_le_crossing hvq (hpv.ne_of_next hvq hT (by omega))
      hba.right_mem hva.symm
    linarith only [ih hpa, hd, hside, hcross]
  obtain ⟨v, hvb, _⟩ := existsUnique_clockwisePrev hT (by omega) hba.left_mem.1
  have hlt := hchord hvb hba.ne (hvb.ne_of_next hba hT (by omega))
  exact hlt.not_ge (abs_sub_le_iff.mp (hf hba.isFaceEdge.symm)).2

theorem SideBounds.neg (hf : O.SideBounds T f) : O.SideBounds T (-f) := by
  intro p q hpq
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact hf hpq

theorem EligibleEar.neg (h : O.EligibleEar T f v) : O.EligibleEar T (-f) v := by
  obtain ⟨hc, p, q, hpv, hvq, hd⟩ := h
  refine ⟨hc, p, q, hpv, hvq, ?_⟩
  rwa [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

theorem WeakExtremum.neg (h : O.WeakExtremum T f v) : O.WeakExtremum T (-f) v :=
  ⟨h.1, h.2.neg⟩

theorem SideBounds.exists_eligibleEar (hf : O.SideBounds T f)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card) : ∃ v, O.EligibleEar T f v := by
  by_contra! hno
  obtain ⟨a, b, hab, _, hmin, hmax, he⟩ :=
    hf.exists_adjacent_extrema_of_no_eligibleEar hT hc hno
  rcases isFaceEdge_iff_clockwiseNext.mp hab with hab | hba
  · have hrev : ∀ w, O.WeakExtremum T (-f) w → w = b ∨ w = a := by
      intro w hw
      exact ((he w).mp (by simpa only [neg_neg] using hw.neg)).symm
    obtain ⟨v, _, _, hv⟩ := hf.neg.exists_eligibleEar_of_increasing hT hc hab
      (fun _ _ => hab.label_lt_of_no_internal_extrema hT (by omega) hmax.neg hrev)
    exact hno v (by simpa only [neg_neg] using hv.neg)
  · obtain ⟨v, _, _, hv⟩ := hf.exists_eligibleEar_of_increasing hT hc hba
      (fun _ _ => hba.label_lt_of_no_internal_extrema hT (by omega) hmin (fun w => (he w).mp))
    exact hno v hv

end DelaunayStretch.Disk
