module

public import DelaunayChains.ChainReduction.SegmentIntersections
public import Mathlib.Data.Sym.Sym2

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set

theorem power_le_on_face {S : Finset Pt} {O O' : Disk}
    (he : Disjoint (S : Set Pt) O'.openDisk) {p : Pt} (hp : p ∈ O.face S) :
    O.power p ≤ O'.power p := by
  refine convexHull_min (s := O.boundarySites S) ?_ (O.convex_power_le O') hp
  intro q hq
  exact ((O.power_eq_zero_iff q).mpr hq.2).le.trans (le_of_not_gt fun hn =>
    Set.disjoint_left.mp he hq.1 ((O'.power_neg_iff q).mp hn))

structure EmptyChord (S : Finset Pt) (O : Disk) (a b : Pt) : Prop where
  ne : a ≠ b
  left : a ∈ O.boundarySites S
  right : b ∈ O.boundarySites S
  clear : Disjoint (S : Set Pt) O.openDisk

namespace EmptyChord

variable {S : Finset Pt} {O O' : Disk} {a b c d p : Pt}
  (h : EmptyChord S O a b) (h' : EmptyChord S O' c d)

include h

theorem symm : EmptyChord S O b a := ⟨h.ne.symm, h.right, h.left, h.clear⟩

theorem inside : openSegment ℝ a b ⊆ O.openDisk :=
  openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall h.left.2)
    (Metric.sphere_subset_closedBall h.right.2) h.ne

theorem in_face : openSegment ℝ a b ⊆ O.face S :=
  (O.convex_face S).openSegment_subset (O.boundarySites_subset_face S h.left)
    (O.boundarySites_subset_face S h.right)

theorem no_site {q : Pt} (hq : q ∈ S) : q ∉ openSegment ℝ a b :=
  fun hp => Set.disjoint_left.mp h.clear hq (h.inside hp)

include h'

theorem contacts_of_meet (hp : p ∈ openSegment ℝ a b) (hp' : p ∈ openSegment ℝ c d) :
    a ∈ O'.circle ∧ b ∈ O'.circle := by
  have he := (ChainReduction.isExposed_zero_of_nonpos (O.powerDiff O') (A := O.face S)
    fun _ hq => sub_nonpos.mpr (power_le_on_face h'.clear hq)).isExtreme
  have hz : p ∈ O.face S ∩ {q | O.powerDiff O' q = 0} :=
    ⟨h.in_face hp, sub_eq_zero.mpr ((power_le_on_face h'.clear (h.in_face hp)).antisymm
      (power_le_on_face h.clear (h'.in_face hp')))⟩
  have ha := O.boundarySites_subset_face S h.left
  have hb := O.boundarySites_subset_face S h.right
  have contact {q : Pt} (hq : q ∈ O.circle) (heq : O.power q - O'.power q = 0) :
      q ∈ O'.circle :=
    (O'.power_eq_zero_iff q).mp ((sub_eq_zero.mp heq).symm.trans ((O.power_eq_zero_iff q).mpr hq))
  exact ⟨contact h.left.2 (he.left_mem_of_mem_openSegment ha hb hz hp).2,
    contact h.right.2 (he.right_mem_of_mem_openSegment ha hb hz hp).2⟩

private theorem subset_of_overlap (hs : (segment ℝ a b ∩ segment ℝ c d).Nontrivial) :
    segment ℝ a b ⊆ segment ℝ c d :=
  ChainReduction.segment_subset_of_nontrivial_inter h.ne (h.no_site h'.left.1)
    (h.no_site h'.right.1) hs

theorem eq_of_meet (shared : O = O' → ({a, b} ∩ {c, d} : Set Pt).Nonempty)
    (hp : p ∈ openSegment ℝ a b) (hp' : p ∈ openSegment ℝ c d) : s(a, b) = s(c, d) := by
  obtain ⟨q, hq, hq'⟩ : ({a, b} ∩ {c, d} : Set Pt).Nonempty := by
    rcases eq_or_ne O O' with e | e
    · exact shared e
    have ⟨ha, hb⟩ := h.contacts_of_meet h' hp hp'
    exact ⟨c, Disk.eq_or_eq_of_mem_circles e h.ne ⟨h.left.2, ha⟩ ⟨h.right.2, hb⟩
      ⟨(h'.contacts_of_meet h hp' hp).1, h'.left.2⟩, mem_insert ..⟩
  have hs : (segment ℝ a b ∩ segment ℝ c d).Nontrivial := by
    have hsite : q ∈ S := (pair_subset h.left.1 h.right.1) hq
    refine ⟨q, ⟨?_, ?_⟩, p, ⟨openSegment_subset_segment _ _ _ hp,
      openSegment_subset_segment _ _ _ hp'⟩, fun e => h.no_site hsite (e.symm ▸ hp)⟩
    · exact pair_subset (left_mem_segment ..) (right_mem_segment ..) hq
    · exact pair_subset (left_mem_segment ..) (right_mem_segment ..) hq'
  have he := Set.Subset.antisymm (h.subset_of_overlap h' hs)
    (h'.subset_of_overlap h (inter_comm _ _ ▸ hs))
  rw [Sym2.eq_iff, ← pair_eq_pair_iff, ← ChainReduction.extremePoints_segment,
    ← ChainReduction.extremePoints_segment c d, he]

end EmptyChord

end DelaunayChains.MeshLimit
