module

public import DelaunayStretch.LowerBound.TransverseTails
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Side Calibration Ladder
open scoped InnerProductSpace

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) {p q : Pt}

section Opposite

variable (hn : 0 < n) (hp : p ∈ supportTail C hn upper) (hq : q ∈ supportTail C hn lower)
include hp hq

theorem supportTail_opposite_inner_nonpos :
    ⟪rightTerminal R n - p, rightTerminal R n - q⟫_ℝ ≤ 0 := by
  have hx := supportTail_abs_x_sub_le C hn hp
  have hy := supportTail_abs_x_sub_le C hn hq
  have he (a b : Pt) : ⟪a, b⟫_ℝ = x a * x b + y a * y b := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, x, y, mul_comm]
  rw [he]
  let v := rightTerminal R n
  change (x v - x p) * (x v - x q) + (y v - y p) * (y v - y q) ≤ 0
  rw [show y v = 0 from rightTerminal_axis C n, zero_sub, zero_sub, neg_mul,
    ← sub_eq_add_neg, sub_nonpos]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem supportTail_opposite_dist_sq :
    dist p (rightTerminal R n) ^ 2 + dist q (rightTerminal R n) ^ 2 ≤ dist p q ^ 2 := by
  let v := rightTerminal R n
  rw [dist_comm p v, dist_comm q v, dist_comm p q, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    ← sub_sub_sub_cancel_left p q v, norm_sub_sq_real (v - p) (v - q)]
  exact add_le_add ((le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (supportTail_opposite_inner_nonpos C hn hp hq))) le_rfl

theorem supportTail_opposite_dist :
    max (dist p (rightTerminal R n)) (dist q (rightTerminal R n)) ≤ dist p q := by
  have h := supportTail_opposite_dist_sq C hn hp hq
  apply max_le <;> apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

end Opposite

theorem railLabel_sub_le_max_remaining (hn : 0 < n) (hp : p ∈ railCurve C n)
    (hq : q ∈ railCurve C n) :
    let P := (twoWingChain C n).P
    |railLabel C n p - railLabel C n q| ≤ max (P - railLabel C n p) (P - railLabel C n q) := by
  intro P
  have ha := sub_nonneg.mpr (railLabel_mem C hn hp).2
  have hb := sub_nonneg.mpr (railLabel_mem C hn hq).2
  rw [← sub_sub_sub_cancel_left (railLabel C n q) (railLabel C n p) P]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ha).trans (le_max_right _ _),
    (sub_le_self _ hb).trans (le_max_left _ _)⟩

theorem supportTail_opposite_chord (hn : 2 ≤ n)
    (hp : p ∈ supportTail C (Nat.zero_lt_of_lt hn) upper)
    (hq : q ∈ supportTail C (Nat.zero_lt_of_lt hn) lower) :
    railK * |railLabel C n p - railLabel C n q| ≤ dist p q := by
  have hn' := Nat.zero_lt_of_lt hn
  have hk : 0 ≤ railK := le_trans (by norm_num) railK_mem.1.le
  have hl := railLabel_sub_le_max_remaining C hn'
    (fullRail_subset_railCurve C n upper (Or.inr hp.1))
    (fullRail_subset_railCurve C n lower (Or.inr hq.1))
  refine (mul_le_mul_of_nonneg_left hl hk).trans ?_
  rw [mul_max_of_nonneg _ _ hk]
  exact (max_le_max (supportTail_chord_to_terminal C hn hp)
    (supportTail_chord_to_terminal C hn hq)).trans (supportTail_opposite_dist C hn' hp hq)

variable (hn : 0 < n)

def rightTerminalPortion : Set Pt := supportTail C hn upper ∪ supportTail C hn lower

def leftTerminalPortion : Set Pt := mirrorPoint '' rightTerminalPortion C hn

theorem rightTerminalPortion_subset : rightTerminalPortion C hn ⊆ railCurve C n := by
  rintro _ (h | h)
  · exact Or.inl (Or.inr h.1)
  · exact Or.inr (Or.inr h.1)

theorem rightTerminalPortion_chord (h : 2 ≤ n) :
    ChordBound C n (rightTerminalPortion C (Nat.zero_lt_of_lt h)) := by
  rintro a (ha | ha) b (hb | hb)
  · exact supportTail_chordBound C h upper ha hb
  · exact supportTail_opposite_chord C h ha hb
  · rw [abs_sub_comm, dist_comm]
    exact supportTail_opposite_chord C h hb ha
  · exact supportTail_chordBound C h lower ha hb

theorem leftTerminalPortion_chord (h : 2 ≤ n) :
    ChordBound C n (leftTerminalPortion C (Nat.zero_lt_of_lt h)) :=
  ChordBound.mirror C (Nat.zero_lt_of_lt h) (rightTerminalPortion_chord C h)
    (rightTerminalPortion_subset C (Nat.zero_lt_of_lt h))

def supportPoint : Fin 5 → Pt :=
  [rootTop R, upperRightSupport R, lowerRightSupport C hn,
    lowerLeftSupport C hn, upperLeftSupport R].get

theorem supportPoint_injective : Function.Injective (supportPoint C hn) :=
  (supports_nodup C hn).injective_get

def railPortion : Fin 5 → Set Pt :=
  [centralUpperRight C n, rightTerminalPortion C hn, centralBottom C hn,
    leftTerminalPortion C hn, centralUpperLeft C n].get

theorem iUnion_railPortion : ⋃ i, railPortion C hn i = railCurve C n := by
  have hu : centralUpperRight C n ∪ supportTail C hn upper = rightRail C n upper :=
    (rightRail_split_at_support C hn upper).1
  have hl : centralLowerRight C hn ∪ supportTail C hn lower = rightRail C n lower :=
    (rightRail_split_at_support C hn lower).1
  simp only [iUnion_fin_add_one_eq_iUnion_succ, iUnion_of_empty, union_empty, Function.comp_apply]
  change centralUpperRight C n ∪ (rightTerminalPortion C hn ∪ (centralBottom C hn ∪
    (leftTerminalPortion C hn ∪ centralUpperLeft C n))) = _
  rw [railCurve, fullRail, fullRail, ← hu, ← hl, centralUpperLeft, centralBottom,
    leftTerminalPortion, rightTerminalPortion, image_union, image_union, image_union]
  ac_rfl

theorem railPortion_subset (i : Fin 5) : railPortion C hn i ⊆ railCurve C n :=
  (subset_iUnion (railPortion C hn) i).trans (iUnion_railPortion C hn).subset

theorem railPortion_chordBound (h : 2 ≤ n) (i : Fin 5) :
    ChordBound C n (railPortion C (Nat.zero_lt_of_lt h) i) := by
  have hn' := Nat.zero_lt_of_lt h
  fin_cases i
  · exact centralUpperRight_chord C hn'
  · exact rightTerminalPortion_chord C h
  · exact centralBottom_chord C hn'
  · exact leftTerminalPortion_chord C h
  · exact centralUpperLeft_chord C hn'

theorem rightTerminalPortion_x_pos (hp : p ∈ rightTerminalPortion C hn) : 0 < x p := by
  have pos {s : Side} (h : p ∈ supportTail C hn s) : 0 < x p := by
    rcases rightRail_x_pos_or_start C h.1 with hx | he
    · exact hx
    have hpre : p ∈ rightPrefix C n s (rightSupport C hn s) :=
      he.symm ▸ rootStart_mem_rightPrefix C hn (rightSupport_mem_rightRail C hn s)
    have hs : p ∈ ({rightSupport C hn s} : Set Pt) :=
      (rightRail_split_at_support C hn s).2.subset ⟨hpre, h⟩
    rw [mem_singleton_iff.mp hs]
    cases s
    · exact upperRightSupport_x_pos R
    · exact lowerRightSupport_x_pos C hn
  exact hp.elim pos pos

private theorem rightTerminalPortion_disjoint_mirror {S : Set Pt}
    (hS : ∀ ⦃a⦄, a ∈ S → 0 ≤ x a) :
    Disjoint (rightTerminalPortion C hn) (mirrorPoint '' S) := by
  apply disjoint_left.mpr
  rintro _ ht ⟨a, ha, rfl⟩
  exact (neg_nonpos.mpr (hS ha)).not_gt (rightTerminalPortion_x_pos C hn ht)

theorem rightTerminalPortion_inter_prefix (s : Side) :
    rightTerminalPortion C hn ∩ rightPrefix C n s (rightSupport C hn s) =
      {rightSupport C hn s} := by
  have hs : supportTail C hn s ⊆ rightTerminalPortion C hn := by
    cases s
    · exact subset_union_left
    · exact subset_union_right
  rw [inter_comm, ← (rightRail_split_at_support C hn s).2]
  refine Subset.antisymm ?_ (inter_subset_inter (Subset.refl _) hs)
  rintro a ⟨ha, ht⟩
  have hv : a ∈ rightRail C n upper ∩ rightRail C n lower → a ∈ supportTail C hn s := by
    rw [rightRail_inter C hn, mem_singleton_iff]
    rintro rfl
    exact rightTerminal_mem_supportTail C hn s
  refine ⟨ha, ?_⟩
  cases s
  · exact ht.elim id fun hl => hv ⟨ha.1, hl.1⟩
  · exact ht.elim (fun hu => hv ⟨hu.1, ha.1⟩) id

theorem mirrorPoint_centralBottom : mirrorPoint '' centralBottom C hn = centralBottom C hn := by
  rw [centralBottom, image_union, mirrorPoint_involutive.leftInverse.image_image, union_comm]

include hn in
private theorem centralUpper_inter :
    centralUpperLeft C n ∩ centralUpperRight C n = {rootTop R} := by
  have ht : rootStart R upper ∈ centralUpperRight C n :=
    rootStart_mem_rightPrefix C hn (rightSupport_mem_rightRail C hn upper)
  have hs : centralUpperRight C n ⊆ rightRail C n upper := fun _ h => h.1
  have he := rightRail_inter_mirror C n upper upper
  rw [ite_eq_left rfl] at he
  rw [inter_comm, ← rootStart_upper]
  exact Subset.antisymm ((inter_subset_inter hs (image_mono hs)).trans he.subset)
    (singleton_subset_iff.mpr ⟨ht, _, ht, mirror_rootStart R upper⟩)

theorem railPortion_inter_next (i : Fin 5) :
    railPortion C hn i ∩ railPortion C hn (i + 1) = {supportPoint C hn (i + 1)} := by
  have hu : rightTerminalPortion C hn ∩ centralUpperRight C n = {upperRightSupport R} :=
    rightTerminalPortion_inter_prefix C hn upper
  have hl : rightTerminalPortion C hn ∩ centralBottom C hn = {lowerRightSupport C hn} := by
    have hd : Disjoint (rightTerminalPortion C hn) (mirrorPoint '' centralLowerRight C hn) :=
      rightTerminalPortion_disjoint_mirror C hn fun _ h => rightRail_x_nonneg C h.1
    rw [centralBottom, inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hd, empty_union]
    exact rightTerminalPortion_inter_prefix C hn lower
  fin_cases i
  · exact (inter_comm _ _).trans hu
  · exact hl
  · change centralBottom C hn ∩ leftTerminalPortion C hn = {lowerLeftSupport C hn}
    rw [inter_comm, leftTerminalPortion, ← mirrorPoint_centralBottom C hn,
      ← image_inter mirrorPoint_involutive.injective, hl, image_singleton]
    rfl
  · change leftTerminalPortion C hn ∩ centralUpperLeft C n = {upperLeftSupport R}
    rw [leftTerminalPortion, centralUpperLeft, ← image_inter mirrorPoint_involutive.injective,
      hu, image_singleton]
    rfl
  · exact centralUpper_inter C hn

theorem railPortion_disjoint_add_two (i : Fin 5) :
    Disjoint (railPortion C hn i) (railPortion C hn (i + 2)) := by
  have hb : Disjoint (centralUpperRight C n) (centralBottom C hn) := by
    apply disjoint_left.mpr
    intro a ha h
    have hy : 0 < y a := rootHalf_height_pos ((mem_centralUpperRight_iff C hn).mp ha).1
    have hl {b : Pt} (h : b ∈ centralLowerRight C hn) : y b ≤ 0 :=
      neg_nonneg.mp (rightRail_height_nonneg C hn h.1)
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact (hl hb).not_gt hy
    · exact (hl h).not_gt hy
  have hu : Disjoint (rightTerminalPortion C hn) (centralUpperLeft C n) :=
    rightTerminalPortion_disjoint_mirror C hn fun _ h => rightRail_x_nonneg C h.1
  fin_cases i
  · exact hb
  · exact rightTerminalPortion_disjoint_mirror C hn fun _ h =>
      (rightTerminalPortion_x_pos C hn h).le
  · have hd := disjoint_image_of_injective mirrorPoint_involutive.injective hb.symm
    rw [mirrorPoint_centralBottom C hn] at hd
    exact hd
  · have hd := disjoint_image_of_injective mirrorPoint_involutive.injective hu
    rw [centralUpperLeft, mirrorPoint_involutive.leftInverse.image_image] at hd
    exact hd
  · exact hu.symm

theorem railPortion_common {i j : Fin 5} (hne : i ≠ j)
    (hi : p ∈ railPortion C hn i) (hj : p ∈ railPortion C hn j) :
    (j = i + 1 ∧ p = supportPoint C hn j) ∨ (i = j + 1 ∧ p = supportPoint C hn i) := by
  have adj (k : Fin 5) (ha : p ∈ railPortion C hn k) (hb : p ∈ railPortion C hn (k + 1)) :
      p = supportPoint C hn (k + 1) :=
    mem_singleton_iff.mp ((railPortion_inter_next C hn k).subset ⟨ha, hb⟩)
  have cases5 : ∀ a b : Fin 5, a = b ∨ b = a + 1 ∨ a = b + 1 ∨ b = a + 2 ∨ a = b + 2 := by
    decide
  rcases (cases5 i j).resolve_left hne with he | he | he | he
  · subst j
    exact Or.inl ⟨rfl, adj i hi hj⟩
  · subst i
    exact Or.inr ⟨rfl, adj j hj hi⟩
  · subst j
    exact (disjoint_left.mp (railPortion_disjoint_add_two C hn i) hi hj).elim
  · subst i
    exact (disjoint_left.mp (railPortion_disjoint_add_two C hn j) hj hi).elim

theorem supportPoint_mem_railPortion_iff (i j : Fin 5) :
    supportPoint C hn i ∈ railPortion C hn j ↔ i = j ∨ i = j + 1 := by
  have ends (k : Fin 5) : supportPoint C hn (k + 1) ∈
      railPortion C hn k ∩ railPortion C hn (k + 1) :=
    (railPortion_inter_next C hn k).symm.subset (mem_singleton _)
  have hi : supportPoint C hn i ∈ railPortion C hn i := by
    simpa only [sub_add_cancel] using (ends (i - 1)).2
  constructor
  · intro hj
    by_cases he : i = j
    · exact Or.inl he
    rcases railPortion_common C hn he hi hj with ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inl (supportPoint_injective C hn h)
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact hi
    · exact (ends j).1

end DelaunayStretch.LowerBound.TwoWingChain
