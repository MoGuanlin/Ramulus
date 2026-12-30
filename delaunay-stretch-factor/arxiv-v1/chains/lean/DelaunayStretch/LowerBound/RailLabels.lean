module

public import DelaunayStretch.LowerBound.RailIncidence
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set Ladder Side

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {i j : Fin (wingCount R n + wingCount R n + 1)} {s t : Side} {p q : Pt}

def arcLabel (n : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) (p : Pt) : ℝ :=
  let Q := twoWingChain C n
  let O := Q.disk i
  label C n (tag i.castSucc s) + O.radius * (O.arcPos s p - O.arcPos s (Q.pos (tag i.castSucc s)))

theorem arcLabel_entrance (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    arcLabel C n i s ((twoWingChain C n).pos (tag i.castSucc s)) =
      label C n (tag i.castSucc s) := by
  simp only [arcLabel, sub_self, mul_zero, add_zero]

theorem arcLabel_exit (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    arcLabel C n i s ((twoWingChain C n).pos (tag i.succ s)) = label C n (tag i.succ s) := by
  change label C n (tag i.castSucc s) + (twoWingChain C n).rail i s = _
  rw [← label_rail, add_sub_cancel]

theorem arcLabel_leftTerminal (n : ℕ) (s : Side) :
    arcLabel C n 0 s (leftTerminal R n) = 0 :=
  arcLabel_entrance C 0 s

theorem arcLabel_rightTerminal (n : ℕ) (s : Side) :
    arcLabel C n (Fin.last _) s (rightTerminal R n) = (twoWingChain C n).P := by
  simpa only [Fin.succ_last, tag_last, twoWingChain_sink, label_sink] using
    arcLabel_exit C (n := n) (Fin.last _) s

theorem arcLabel_sub (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) (p q : Pt) :
    arcLabel C n i s q - arcLabel C n i s p =
      let O := (twoWingChain C n).disk i
      O.radius * (O.arcPos s q - O.arcPos s p) := by
  simp only [arcLabel, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right]

theorem isCompact_arc (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    IsCompact (arc C n i s) :=
  isCompact_Icc.image (((twoWingChain C n).disk i).continuous_arcPoint s)

theorem continuousOn_arcPos (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    ContinuousOn (((twoWingChain C n).disk i).arcPos s) (arc C n i s) := by
  let Q := twoWingChain C n
  let O := Q.disk i
  let I := Icc (O.arcPos s (Q.pos (tag i.castSucc s))) (O.arcPos s (Q.pos (tag i.succ s)))
  have hi : LeftInvOn (O.arcPos s) (O.arcPoint s) I := fun _ ha =>
    O.arcPos_arcPoint s ⟨(Complex.neg_pi_lt_arg _).trans_le ha.1, ha.2.trans (Complex.arg_le_pi _)⟩
  change ContinuousOn (O.arcPos s) (O.arcPoint s '' I)
  refine continuousOn_iff_isClosed.mpr fun F hF => ⟨O.arcPoint s '' (F ∩ I),
    ((isCompact_Icc.inter_left hF).image (O.continuous_arcPoint s)).isClosed, ?_⟩
  rw [hi.image_inter', inter_assoc, inter_self]

theorem continuousOn_arcLabel (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    ContinuousOn (arcLabel C n i s) (arc C n i s) :=
  continuousOn_const.add (continuousOn_const.mul ((continuousOn_arcPos C i s).sub continuousOn_const))

private theorem arcLabel_of_lt (hij : i < j) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s)
    (he : p = q) : arcLabel C n i s p = arcLabel C n j s q := by
  obtain ⟨rfl, rfl, hl⟩ := (arc_eq_iff C hij hp hq).mp he
  rw [arcLabel_exit, arcLabel_entrance, hl]

private theorem arcLabel_opposite (hn : 0 < n) (hp : p ∈ arc C n i upper)
    (hq : p ∈ arc C n j lower) : arcLabel C n i upper p = arcLabel C n j lower p := by
  rcases (opposite_arc_eq_iff C hn hp hq).mp rfl with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
  · rw [arcLabel_leftTerminal, arcLabel_leftTerminal]
  · rw [arcLabel_rightTerminal, arcLabel_rightTerminal]

theorem arcLabel_agree (hn : 0 < n) (hp : p ∈ arc C n i s) (hq : p ∈ arc C n j t) :
    arcLabel C n i s p = arcLabel C n j t p := by
  by_cases h : s = t
  · subst t
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact arcLabel_of_lt C hij hp hq rfl
    · rfl
    · exact (arcLabel_of_lt C hji hq hp rfl).symm
  cases s <;> cases t
  · exact (h rfl).elim
  · exact arcLabel_opposite C hn hp hq
  · exact (arcLabel_opposite C hn hq hp).symm
  · exact (h rfl).elim

def railLabel (n : ℕ) (p : Pt) : ℝ := by
  classical
  exact if h : ∃ i s, p ∈ arc C n i s then arcLabel C n h.choose h.choose_spec.choose p else 0

theorem railLabel_eq_arcLabel (hn : 0 < n) (hp : p ∈ arc C n i s) :
    railLabel C n p = arcLabel C n i s p := by
  have h : ∃ j t, p ∈ arc C n j t := ⟨i, s, hp⟩
  rw [railLabel, dite_eq_left h]
  exact arcLabel_agree C hn h.choose_spec.choose_spec hp

theorem railLabel_sub (hn : 0 < n) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s) :
    railLabel C n q - railLabel C n p =
      let O := (twoWingChain C n).disk i
      O.radius * (O.arcPos s q - O.arcPos s p) := by
  rw [railLabel_eq_arcLabel C hn hp, railLabel_eq_arcLabel C hn hq, arcLabel_sub]

theorem railLabel_tag (hn : 0 < n) (a : Fin (wingCount R n + wingCount R n + 2)) (s : Side) :
    railLabel C n ((twoWingChain C n).pos (tag a s)) = label C n (tag a s) := by
  cases a using Fin.cases with
  | zero =>
    exact (railLabel_eq_arcLabel C hn (entrance_mem_arc C 0 s)).trans (arcLabel_entrance C 0 s)
  | succ i => exact (railLabel_eq_arcLabel C hn (exit_mem_arc C i s)).trans (arcLabel_exit C i s)

theorem railLabel_at_pos (hn : 0 < n) (v : Tag (wingCount R n + wingCount R n)) :
    railLabel C n ((twoWingChain C n).pos v) = label C n v := by
  cases v with
  | source => exact railLabel_tag C hn 0 upper
  | gate j s => simpa only [tag_gate] using railLabel_tag C hn j.castSucc.succ s
  | sink => simpa only [tag_last] using railLabel_tag C hn (Fin.last _) upper

theorem railLabel_leftTerminal (hn : 0 < n) : railLabel C n (leftTerminal R n) = 0 :=
  railLabel_at_pos C hn .source

theorem railLabel_rightTerminal (hn : 0 < n) :
    railLabel C n (rightTerminal R n) = (twoWingChain C n).P :=
  railLabel_at_pos C hn .sink

theorem railLabel_rung (hn : 0 < n) (j : Fin (wingCount R n + wingCount R n)) :
    let Q := twoWingChain C n
    |railLabel C n (Q.pos (.gate j upper)) - railLabel C n (Q.pos (.gate j lower))| =
      dist (Q.pos (.gate j upper)) (Q.pos (.gate j lower)) := by
  dsimp only
  rw [railLabel_at_pos C hn, railLabel_at_pos C hn, label_rung]

theorem continuousOn_railLabel (hn : 0 < n) : ContinuousOn (railLabel C n) (railCurve C n) := by
  rw [← iUnion_arcs]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun i => (isCompact_iUnion (isCompact_arc C i)).isClosed) fun i => ?_
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun s => (isCompact_arc C i s).isClosed) fun s => ?_
  exact (continuousOn_arcLabel C i s).congr fun _ hp => railLabel_eq_arcLabel C hn hp

theorem dist_le_railLabel_sub (hn : 0 < n) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s)
    (h : ((twoWingChain C n).disk i).arcPos s p ≤ ((twoWingChain C n).disk i).arcPos s q) :
    dist p q ≤ railLabel C n q - railLabel C n p := by
  rw [railLabel_sub C hn hp hq]
  exact Disk.chord_le_arc _ s _ _ ((mem_arc_iff C).mp hp).1 ((mem_arc_iff C).mp hq).1 h

theorem railLabel_arc_bounds (hn : 0 < n) (hp : p ∈ arc C n i s) :
    dist ((twoWingChain C n).pos (tag i.castSucc s)) p ≤
        railLabel C n p - label C n (tag i.castSucc s) ∧
      dist p ((twoWingChain C n).pos (tag i.succ s)) ≤
        label C n (tag i.succ s) - railLabel C n p := by
  obtain ⟨_, hl, hu⟩ := (mem_arc_iff C).mp hp
  rw [← railLabel_tag C hn, ← railLabel_tag C hn]
  exact ⟨dist_le_railLabel_sub C hn (entrance_mem_arc C i s) hp hl,
    dist_le_railLabel_sub C hn hp (exit_mem_arc C i s) hu⟩

theorem railLabel_mem_arc (hn : 0 < n) (hp : p ∈ arc C n i s) :
    railLabel C n p ∈ Icc (label C n (tag i.castSucc s)) (label C n (tag i.succ s)) := by
  obtain ⟨hl, hu⟩ := railLabel_arc_bounds C hn hp
  exact ⟨sub_nonneg.mp (dist_nonneg.trans hl), sub_nonneg.mp (dist_nonneg.trans hu)⟩

theorem railLabel_mem (hn : 0 < n) (hp : p ∈ railCurve C n) :
    railLabel C n p ∈ Icc 0 (twoWingChain C n).P := by
  rw [← iUnion_arcs] at hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨s, hs⟩ := mem_iUnion.mp hi
  obtain ⟨hl, hu⟩ := railLabel_mem_arc C hn hs
  exact ⟨(label_mem C n _).1.trans hl, hu.trans (label_mem C n _).2⟩

theorem dist_le_label_sub (s : Side) {a b : Fin (wingCount R n + wingCount R n + 2)}
    (hab : a ≤ b) :
    dist ((twoWingChain C n).pos (tag a s)) ((twoWingChain C n).pos (tag b s)) ≤
      label C n (tag b s) - label C n (tag a s) := by
  induction b using Fin.induction with
  | zero => rw [le_antisymm hab (Fin.zero_le a), dist_self, sub_self]
  | succ k ih =>
    rcases hab.eq_or_lt with he | h
    · rw [he, dist_self, sub_self]
    have hstep : dist ((twoWingChain C n).pos (tag k.castSucc s))
        ((twoWingChain C n).pos (tag k.succ s)) ≤
        label C n (tag k.succ s) - label C n (tag k.castSucc s) := by
      rw [label_rail]
      exact (twoWingChain C n).dist_le_weight (.rail k s)
    exact (dist_triangle _ _ _).trans
      ((add_le_add (ih (Fin.le_castSucc_iff.mpr h)) hstep).trans_eq (sub_add_sub_cancel' _ _ _))

theorem dist_le_railLabel_sub_of_lt (hn : 0 < n) (hij : i < j)
    (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s) :
    dist p q ≤ railLabel C n q - railLabel C n p := by
  have hl := (railLabel_arc_bounds C hn hp).2
  have hm := dist_le_label_sub C s (Fin.succ_le_castSucc_iff.mpr hij)
  have hr := (railLabel_arc_bounds C hn hq).1
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hl hm) hr).trans_eq ?_)
  rw [sub_add_sub_cancel', sub_add_sub_cancel']

theorem dist_le_abs_railLabel_sub (hn : 0 < n) (hp : p ∈ fullRail C n s) (hq : q ∈ fullRail C n s) :
    dist p q ≤ |railLabel C n p - railLabel C n q| := by
  rw [← iUnion_arc] at hp hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp hq
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [abs_sub_comm]
    exact (dist_le_railLabel_sub_of_lt C hn hij hi hj).trans (le_abs_self _)
  · let O := (twoWingChain C n).disk i
    rcases le_total (O.arcPos s p) (O.arcPos s q) with h | h
    · rw [abs_sub_comm]
      exact (dist_le_railLabel_sub C hn hi hj h).trans (le_abs_self _)
    · rw [dist_comm]
      exact (dist_le_railLabel_sub C hn hj hi h).trans (le_abs_self _)
  · rw [dist_comm]
    exact (dist_le_railLabel_sub_of_lt C hn hji hj hi).trans (le_abs_self _)

theorem fullRail_subset_railCurve (n : ℕ) (s : Side) : fullRail C n s ⊆ railCurve C n := by
  cases s
  · exact subset_union_left
  · exact subset_union_right

theorem railLabel_bijOn (hn : 0 < n) (s : Side) :
    BijOn (railLabel C n) (fullRail C n s) (Icc 0 (twoWingChain C n).P) := by
  have hs := fullRail_subset_railCurve C n s
  refine ⟨fun _ hp => railLabel_mem C hn (hs hp), ?_, ?_⟩
  · intro p hp q hq he
    have hd := dist_le_abs_railLabel_sub C hn hp hq
    rw [he, sub_self, abs_zero] at hd
    exact dist_le_zero.mp hd
  · have hv := rightTerminal_mem_rightRail C n s
    have hu : leftTerminal R n ∈ fullRail C n s := Or.inl (mem_image_of_mem mirrorPoint hv)
    have h := (isPathConnected_fullRail C n s).isConnected.isPreconnected.intermediate_value
      hu (Or.inr hv) ((continuousOn_railLabel C hn).mono hs)
    rwa [railLabel_leftTerminal C hn, railLabel_rightTerminal C hn] at h

def railParam (hn : 0 < n) (s : Side) : Icc 0 (twoWingChain C n).P ≃ₜ fullRail C n s := by
  letI := isCompact_iff_compactSpace.mp (isCompact_fullRail C n s)
  have hb := railLabel_bijOn C hn s
  have hc := (continuousOn_railLabel C hn).mono (fullRail_subset_railCurve C n s)
  exact (Continuous.homeoOfEquivCompactToT2 (f := hb.equiv _) (hc.mapsToRestrict hb.mapsTo)).symm

theorem railLabel_railParam (hn : 0 < n) (s : Side) (a : Icc 0 (twoWingChain C n).P) :
    railLabel C n (railParam C hn s a) = a :=
  congrArg Subtype.val ((railParam C hn s).symm_apply_apply a)

end DelaunayStretch.LowerBound.TwoWingChain
