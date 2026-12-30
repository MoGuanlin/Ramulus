module

public import DelaunayStretch.LowerBound.PolygonNeighbors
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Disk
open Side Set Real
attribute [local instance] LinearOrder.toCircularOrder

variable {O : Disk} {T : Finset Pt} {a b p q v w : Pt} {f : Pt → ℝ}

theorem clockwiseGap_nonneg (ha : a ∈ O.circle) (hb : b ∈ O.circle) :
    0 ≤ O.clockwiseGap a b := by
  rcases eq_or_ne a b with rfl | h
  · simp [clockwiseGap]
  · exact (clockwiseGap_pos ha hb h).le

theorem dist_eq_sin_half_clockwiseGap (ha : a ∈ O.circle) (hb : b ∈ O.circle) :
    dist a b = 2 * O.radius * sin (O.clockwiseGap a b / 2) := by
  unfold clockwiseGap
  split
  · exact O.dist_eq_sin_half_arcPos upper ha hb ‹_›
  next h =>
    rw [dist_comm, O.dist_eq_sin_half_arcPos upper hb ha (le_of_not_ge h),
      show (O.arcPos upper b - O.arcPos upper a + 2 * π) / 2 =
        π - (O.arcPos upper a - O.arcPos upper b) / 2 by ring, sin_pi_sub]

theorem dist_lt_of_clockwiseGap_lt (ha : a ∈ O.circle) (hb : b ∈ O.circle)
    (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (hlt : O.clockwiseGap a b < O.clockwiseGap p q) (hπ : O.clockwiseGap p q ≤ π) :
    dist a b < dist p q := by
  rw [dist_eq_sin_half_clockwiseGap ha hb, dist_eq_sin_half_clockwiseGap hp hq]
  apply mul_lt_mul_of_pos_left _ (mul_pos zero_lt_two O.radius_pos)
  exact sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith only [pi_pos, clockwiseGap_nonneg ha hb])
    (by linarith only [hπ]) (by linarith only [hlt])

theorem ClockwiseNext.max_dist_lt_of_gap_add_le_pi (hav : O.ClockwiseNext T a v)
    (hvb : O.ClockwiseNext T v b) (hab : a ≠ b)
    (hπ : O.clockwiseGap a v + O.clockwiseGap v b ≤ π) :
    max (dist a v) (dist v b) < dist a b := by
  have ha := hav.left_mem.2
  have hv := hav.right_mem.2
  have hb := hvb.right_mem.2
  rw [hav.gap_add hvb hab] at hπ
  refine max_lt (dist_lt_of_clockwiseGap_lt ha hv ha hb ?_ hπ)
    (dist_lt_of_clockwiseGap_lt hv hb ha hb ?_ hπ)
  · rw [← hav.gap_add hvb hab]
    exact lt_add_of_pos_right _ (clockwiseGap_pos hv hb hvb.ne)
  · rw [← hav.gap_add hvb hab]
    exact lt_add_of_pos_left _ (clockwiseGap_pos ha hv hav.ne)

def WeakExtremum (O : Disk) (T : Finset Pt) (f : Pt → ℝ) (v : Pt) : Prop :=
  v ∈ T ∧ IsExtrOn f {p | O.IsFaceEdge T v p} v

theorem weakExtremum_of_isExtrOn (hv : v ∈ T) (h : IsExtrOn f (T : Set Pt) v) :
    O.WeakExtremum T f v :=
  ⟨hv, h.of_subset fun _ hp => (IsFaceEdge.right_mem hp).1⟩

theorem ClockwiseNext.isFaceEdge_iff_eq (hav : O.ClockwiseNext T a v)
    (hvb : O.ClockwiseNext T v b) : O.IsFaceEdge T v p ↔ p = a ∨ p = b := by
  rw [isFaceEdge_iff_clockwiseNext]
  constructor
  · rintro (h | h)
    · exact Or.inr (h.unique hvb)
    · exact Or.inl (h.unique_left hav)
  · rintro (rfl | rfl)
    · exact Or.inr hav
    · exact Or.inl hvb

theorem weakExtremum_iff (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) :
    O.WeakExtremum T f v ↔
      (f v ≤ f a ∧ f v ≤ f b) ∨ (f a ≤ f v ∧ f b ≤ f v) := by
  have he : {p | O.IsFaceEdge T v p} = {a, b} := Set.ext fun _ => hav.isFaceEdge_iff_eq hvb
  rw [WeakExtremum, he, and_iff_right (show v ∈ T from hav.right_mem.1)]
  change IsMinOn f {a, b} v ∨ IsMaxOn f {a, b} v ↔ _
  simp only [isMinOn_iff, isMaxOn_iff, forall_mem_insert, forall_mem_singleton]

theorem not_weakExtremum_iff (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) :
    ¬O.WeakExtremum T f v ↔
      (f a < f v ∧ f v < f b) ∨ (f b < f v ∧ f v < f a) := by
  rw [weakExtremum_iff hav hvb]
  grind

theorem WeakExtremum.abs_sub_le_max_dist (hv : O.WeakExtremum T f v)
    (hf : O.SideBounds T f) (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) :
    |f a - f b| ≤ max (dist a v) (dist v b) := by
  have h₁ := abs_sub_le_iff.mp ((hf hav.isFaceEdge).trans (le_max_left _ (dist v b)))
  have h₂ := abs_sub_le_iff.mp ((hf hvb.isFaceEdge).trans (le_max_right (dist a v) _))
  apply abs_sub_le_iff.mpr
  rcases (weakExtremum_iff hav hvb).mp hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨(sub_le_sub_left hb _).trans h₁.1, (sub_le_sub_left ha _).trans h₂.2⟩
  · exact ⟨(sub_le_sub_right ha _).trans h₂.1, (sub_le_sub_right hb _).trans h₁.2⟩

theorem WeakExtremum.pi_lt_gap_add (hv : O.WeakExtremum T f v)
    (hf : O.SideBounds T f) (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card)
    (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b)
    (hi : ¬O.EligibleEar T f v) : π < O.clockwiseGap a v + O.clockwiseGap v b := by
  by_contra! hπ
  have hab := hav.ne_of_next hvb hT (by omega)
  exact hi ((eligibleEar_iff hc hav hvb).mpr ((hv.abs_sub_le_max_dist hf hav hvb).trans
    (hav.max_dist_lt_of_gap_add_le_pi hvb hab hπ).le))

theorem ClockwiseNext.gap_split_of_not_next (hvb : O.ClockwiseNext T v b)
    (hpw : O.ClockwiseNext T p w) (hvw : v ≠ w) (hn : ¬O.ClockwiseNext T v w) :
    O.clockwiseGap v b + (O.clockwiseGap b p + O.clockwiseGap p w) =
      O.clockwiseGap v w := by
  have hbw : b ≠ w := by rintro rfl; exact hn hvb
  have hsub : O.clockwiseGap b p + O.clockwiseGap p w = O.clockwiseGap b w := by
    rcases eq_or_ne b p with rfl | hbp
    · simp [clockwiseGap]
    · exact clockwiseGap_add_of_sbtw (hpw.sbtw_of_mem hvb.right_mem hbp hbw).cyclic_right
  rw [hsub]
  exact clockwiseGap_add_of_sbtw (hvb.sbtw_of_mem hpw.right_mem hvw.symm hbw.symm)

theorem incident_gaps_le_two_pi (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b)
    (hpw : O.ClockwiseNext T p w) (hwq : O.ClockwiseNext T w q)
    (hvw : v ≠ w) (hn : ¬O.IsFaceEdge T v w) :
    (O.clockwiseGap a v + O.clockwiseGap v b) +
      (O.clockwiseGap p w + O.clockwiseGap w q) ≤ 2 * π := by
  rw [isFaceEdge_iff_clockwiseNext, not_or] at hn
  have h₁ := hvb.gap_split_of_not_next hpw hvw hn.1
  have h₂ := hwq.gap_split_of_not_next hav hvw.symm hn.2
  linarith only [h₁, h₂, clockwiseGap_add_reverse hav.right_mem.2 hpw.right_mem.2 hvw,
    clockwiseGap_nonneg hvb.right_mem.2 hpw.left_mem.2,
    clockwiseGap_nonneg hwq.right_mem.2 hav.left_mem.2]

theorem WeakExtremum.isFaceEdge_of_ineligible (hv : O.WeakExtremum T f v)
    (hw : O.WeakExtremum T f w) (hf : O.SideBounds T f) (hT : (T : Set Pt) ⊆ O.circle)
    (hc : 4 ≤ T.card) (hvw : v ≠ w) (hi : ¬O.EligibleEar T f v) (hj : ¬O.EligibleEar T f w) :
    O.IsFaceEdge T v w := by
  obtain ⟨a, b, hav, hvb, _⟩ := exists_clockwiseNeighbors hT (by omega) hv.1
  obtain ⟨p, q, hpw, hwq, _⟩ := exists_clockwiseNeighbors hT (by omega) hw.1
  by_contra hn
  have h := add_lt_add (hv.pi_lt_gap_add hf hT hc hav hvb hi)
    (hw.pi_lt_gap_add hf hT hc hpw hwq hj)
  rw [← two_mul] at h
  exact h.not_ge (incident_gaps_le_two_pi hav hvb hpw hwq hvw hn)

theorem SideBounds.isFaceEdge_of_no_eligibleEar (hf : O.SideBounds T f)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card) (hno : ∀ p, ¬O.EligibleEar T f p)
    (hv : O.WeakExtremum T f v) (hw : O.WeakExtremum T f w) (hvw : v ≠ w) :
    O.IsFaceEdge T v w :=
  hv.isFaceEdge_of_ineligible hw hf hT hc hvw (hno v) (hno w)

theorem eligibleEar_of_constant (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card)
    (hv : v ∈ T) {c : ℝ} (h : ∀ p ∈ T, f p = c) : O.EligibleEar T f v := by
  obtain ⟨a, b, hav, hvb, _⟩ := exists_clockwiseNeighbors hT (by omega) hv
  rw [eligibleEar_iff hc hav hvb, h a hav.left_mem.1, h b hvb.right_mem.1, sub_self, abs_zero]
  exact dist_nonneg

theorem IsFaceEdge.not_isFaceEdge_of_common_neighbor (hav : O.IsFaceEdge T a v)
    (hvb : O.IsFaceEdge T v b) (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card) :
    ¬O.IsFaceEdge T a b := by
  intro he
  rcases isFaceEdge_iff_clockwiseNext.mp hav with h | h <;>
    rcases isFaceEdge_iff_clockwiseNext.mp hvb with k | k
  · exact not_isFaceEdge_neighbors hT hc h k he
  · exact he.ne (h.unique_left k)
  · exact he.ne (h.unique k)
  · exact not_isFaceEdge_neighbors hT hc k h he.symm

theorem SideBounds.exists_adjacent_extrema_of_no_eligibleEar (hf : O.SideBounds T f)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card) (hno : ∀ p, ¬O.EligibleEar T f p) :
    ∃ a b, O.IsFaceEdge T a b ∧ f a < f b ∧
      IsMinOn f (T : Set Pt) a ∧ IsMaxOn f (T : Set Pt) b ∧
      ∀ v, O.WeakExtremum T f v ↔ v = a ∨ v = b := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hmin⟩ := T.exists_min_image f hne
  obtain ⟨b, hb, hmax⟩ := T.exists_max_image f hne
  have hlt : f a < f b := by
    by_contra! hba
    exact hno a (eligibleEar_of_constant hT hc ha (c := f a) fun p hp =>
      ((hmax p hp).trans hba).antisymm (hmin p hp))
  have h₁ : IsMinOn f (T : Set Pt) a := isMinOn_iff.mpr hmin
  have h₂ : IsMaxOn f (T : Set Pt) b := isMaxOn_iff.mpr hmax
  have ea : O.WeakExtremum T f a := weakExtremum_of_isExtrOn ha h₁.isExtrOn
  have eb : O.WeakExtremum T f b := weakExtremum_of_isExtrOn hb h₂.isExtrOn
  have he := hf.isFaceEdge_of_no_eligibleEar hT hc hno ea eb (ne_of_apply_ne f hlt.ne)
  refine ⟨a, b, he, hlt, h₁, h₂, fun v => ⟨?_, ?_⟩⟩
  · intro ev
    by_contra! h
    have hav := hf.isFaceEdge_of_no_eligibleEar hT hc hno ea ev h.1.symm
    have hvb := hf.isFaceEdge_of_no_eligibleEar hT hc hno ev eb h.2
    exact hav.not_isFaceEdge_of_common_neighbor hvb hT hc he
  · rintro (rfl | rfl) <;> assumption

end DelaunayStretch.Disk
