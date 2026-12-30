module

public import DelaunayStretch.Transfer.ArcEdges
public import Mathlib.Order.Circular
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Side Real AffineMap
open scoped InnerProductSpace

def chordSide (a b : Pt) : Pt →ᵃ[ℝ] ℝ :=
  let v : Pt := !₂[y a - y b, x b - x a]
  (innerₗ Pt v).toAffineMap - AffineMap.const ℝ Pt ⟪v, a⟫_ℝ

theorem chordSide_apply (a b p : Pt) :
    chordSide a b p = (x b - x a) * (y p - y a) - (y b - y a) * (x p - x a) := by
  change ⟪(!₂[y a - y b, x b - x a] : Pt), p⟫_ℝ -
    ⟪(!₂[y a - y b, x b - x a] : Pt), a⟫_ℝ = _
  simp [PiLp.inner_apply, Fin.sum_univ_two, x, y]
  ring

theorem chordSide_swap (a b p : Pt) : chordSide b a p = -chordSide a b p := by
  rw [chordSide_apply, chordSide_apply]
  ring

namespace Disk

variable {O : Disk} {a b p : Pt} {S : Finset Pt}
attribute [local instance] LT.toSBtw

def ClockwiseNext (O : Disk) (S : Finset Pt) (a b : Pt) : Prop :=
  a ∈ O.boundarySites S ∧ b ∈ O.boundarySites S ∧ a ≠ b ∧
    ∀ p ∈ O.boundarySites S, ¬sbtw (O.arcPos upper a) (O.arcPos upper p) (O.arcPos upper b)

theorem chordSide_eq_arcCut (s : Side) (ha : a ∈ O.circle) (hb : b ∈ O.circle) (p : Pt) :
    chordSide a b p = (if s = upper then 1 else -1 : ℝ) *
      (2 * sin ((O.arcPos s b - O.arcPos s a) / 2)) * O.arcCut s a b p := by
  have hx : x b - x a = O.radius * (sin (O.arcPos s b) - sin (O.arcPos s a)) := by
    conv_rhs =>
      rw [mul_sub, ← add_sub_add_left_eq_sub _ _ (x O.center), ← O.x_arcPoint, ← O.x_arcPoint,
        O.arcPoint_arcPos s ha, O.arcPoint_arcPos s hb]
  have hy : s.height b - s.height a =
      O.radius * (cos (O.arcPos s b) - cos (O.arcPos s a)) := by
    conv_rhs =>
      rw [mul_sub, ← add_sub_add_left_eq_sub _ _ (s.height O.center), ← O.height_arcPoint,
        ← O.height_arcPoint, O.arcPoint_arcPos s ha, O.arcPoint_arcPos s hb]
  rw [sin_sub_sin] at hx
  rw [cos_sub_cos] at hy
  rw [chordSide_apply, hx, arcCut_apply, add_comm (O.arcPos s a)]
  cases s <;> simp only [height, neg_sub_neg] at hy
  · rw [hy]
    simp [PiLp.inner_apply, Fin.sum_univ_two, arcPoint, x, y]
    ring
  · rw [← neg_sub (y a) (y b), hy]
    simp [PiLp.inner_apply, Fin.sum_univ_two, arcPoint, x, y]
    ring

theorem chordSide_pos_iff (ha : a ∈ O.circle) (hb : b ∈ O.circle) (hp : p ∈ O.circle) :
    0 < chordSide a b p ↔ sbtw (O.arcPos upper a) (O.arcPos upper p) (O.arcPos upper b) := by
  rw [chordSide_eq_arcCut upper ha hb, ite_eq_left rfl, one_mul, O.arcCut_eq upper ha hp, sbtw_iff]
  have hr := pow_pos O.radius_pos 2
  simp only [mul_pos_iff, mul_neg_iff, hr, hr.not_gt, zero_lt_two, zero_lt_two.not_gt,
    sin_half_arcPos_sub_pos_iff, sin_half_arcPos_sub_neg_iff]
  grind

theorem clockwiseNext_iff_chordSide :
    O.ClockwiseNext S a b ↔ a ∈ O.boundarySites S ∧ b ∈ O.boundarySites S ∧
      a ≠ b ∧ ∀ p ∈ O.boundarySites S, chordSide a b p ≤ 0 := by
  unfold ClockwiseNext
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun _ =>
    forall_congr' fun p => forall_congr' fun hp => ?_
  rw [← chordSide_pos_iff ha.2 hb.2 hp.2, not_lt]

theorem chordSide_eq_zero_iff (ha : a ∈ O.circle) (hb : b ∈ O.circle) (hp : p ∈ O.circle)
    (hne : a ≠ b) : chordSide a b p = 0 ↔ p = a ∨ p = b := by
  have h : sin ((O.arcPos upper b - O.arcPos upper a) / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne ((O.arcPos_injOn upper).ne ha hb hne) with h | h
    · exact ((O.sin_half_arcPos_sub_pos_iff upper b a).mpr h).ne'
    · exact ((O.sin_half_arcPos_sub_neg_iff upper b a).mpr h).ne
  rw [chordSide_eq_arcCut upper ha hb, ite_eq_left rfl, one_mul, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero h), O.arcCut_eq_zero_iff upper ha hb hp]

theorem ClockwiseNext.unique (h : O.ClockwiseNext S a b) (h' : O.ClockwiseNext S a p) :
    b = p := by
  obtain ⟨ha, hb, hab, h₁⟩ := clockwiseNext_iff_chordSide.mp h
  obtain ⟨_, hp, hap, h₂⟩ := clockwiseNext_iff_chordSide.mp h'
  have hz : chordSide a b p = 0 := (h₁ p hp).antisymm (by
    have he : chordSide a p b = -chordSide a b p := by rw [chordSide_apply, chordSide_apply]; ring
    exact neg_nonpos.mp (he ▸ h₂ b hb))
  exact (((chordSide_eq_zero_iff ha.2 hb.2 hp.2 hab).mp hz).resolve_left hap.symm).symm

theorem ClockwiseNext.isFaceEdge (h : O.ClockwiseNext S a b) : O.IsFaceEdge S a b := by
  obtain ⟨ha, hb, hab, hside⟩ := clockwiseNext_iff_chordSide.mp h
  have he : O.boundarySites S ∩ {p | chordSide a b p = 0} = {a, b} := by
    have hs : ({a, b} : Set Pt) ⊆ O.boundarySites S :=
      insert_subset ha (singleton_subset_iff.mpr hb)
    exact Subset.antisymm (fun _ hp => (chordSide_eq_zero_iff ha.2 hb.2 hp.1.2 hab).mp hp.2)
      (fun _ hp => ⟨hs hp, (chordSide_eq_zero_iff ha.2 hb.2 (hs hp).2 hab).mpr hp⟩)
  refine ⟨hab, ?_⟩
  rw [← convexHull_pair, ← he]
  exact Transfer.isExposed_convexHull_zero _ hside

theorem mem_segment_of_chordSide_eq_zero (ha : a ∈ O.circle) (hb : b ∈ O.circle)
    (hab : a ≠ b) (hp : p ∈ O.closedDisk) (hz : chordSide a b p = 0) :
    p ∈ segment ℝ a b := by
  have hl : p ∈ line[ℝ, a, b] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    rw [chordSide_apply, sub_eq_zero] at hz
    suffices ∃ t : ℝ, t * (x b - x a) = x p - x a ∧ t * (y b - y a) = y p - y a by
      obtain ⟨t, ht, ht'⟩ := this
      refine ⟨t, ?_⟩
      rw [lineMap_apply_module']
      exact PiLp.ext (Fin.forall_fin_two.mpr ⟨eq_sub_iff_add_eq.mp ht, eq_sub_iff_add_eq.mp ht'⟩)
    by_cases hx : x b = x a
    · have hy : y b - y a ≠ 0 :=
        sub_ne_zero.mpr fun h => hab.symm (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, h⟩))
      rw [hx, sub_self, zero_mul] at hz
      exact ⟨_, by rw [hx, sub_self, mul_zero, (mul_eq_zero.mp hz.symm).resolve_left hy],
        div_mul_cancel₀ _ hy⟩
    · refine ⟨_, div_mul_cancel₀ _ (sub_ne_zero.mpr hx), ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hx), mul_comm, ← hz, mul_comm]
  have hc := collinear_insert_of_mem_affineSpan_pair hl
  rw [Set.insert_comm] at hc
  exact (hc.wbtw_of_dist_eq_of_dist_le ((O.mem_circle _).mp ha) ((O.mem_closedDisk _).mp hp)
    ((O.mem_circle _).mp hb) hab).mem_segment

theorem isFaceEdge_iff_clockwiseNext :
    O.IsFaceEdge S a b ↔ O.ClockwiseNext S a b ∨ O.ClockwiseNext S b a := by
  refine ⟨fun he => ?_, fun h => h.elim ClockwiseNext.isFaceEdge (fun e => e.isFaceEdge.symm)⟩
  have ha := he.left_mem
  have hb := he.right_mem
  rw [clockwiseNext_iff_chordSide, clockwiseNext_iff_chordSide]
  by_cases h : ∀ p ∈ O.boundarySites S, chordSide a b p ≤ 0
  · exact Or.inl ⟨ha, hb, he.ne, h⟩
  push Not at h
  obtain ⟨p, hp, hpos⟩ := h
  refine Or.inr ⟨hb, ha, he.ne.symm, fun q hq => ?_⟩
  rw [chordSide_swap, neg_nonpos]
  by_contra! hneg
  have hc := (chordSide a b).continuous_of_finiteDimensional.comp
    (lineMap q p (k := ℝ)).continuous_of_finiteDimensional
  obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ _ from by simpa using And.intro hneg hpos)
  have hs : lineMap q p t ∈ openSegment ℝ q p := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨_, ht, rfl⟩
  have hq' := O.boundarySites_subset_face S hq
  have hp' := O.boundarySites_subset_face S hp
  have hd := O.face_subset_closedDisk S ((O.convex_face S).openSegment_subset hq' hp' hs)
  have hm := mem_segment_of_chordSide_eq_zero ha.2 hb.2 he.ne hd hz
  have hqseg := he.exposed.isExtreme.left_mem_of_mem_openSegment hq' hp' hm hs
  have heq : q ∈ ({a, b} : Set Pt) := he.inter_boundarySites ▸ ⟨hqseg, hq⟩
  exact hneg.ne ((chordSide_eq_zero_iff ha.2 hb.2 hq.2 he.ne).mpr heq)

end Disk
end DelaunayStretch
