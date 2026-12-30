module

public import DelaunayStretch.LowerBound.RailCurve
import Mathlib.Order.Fin.Basic

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set Ladder Side

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {i j : Fin (wingCount R n + wingCount R n + 1)} {s : Side} {p q : Pt}

def arc (n : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) : Set Pt :=
  let Q := twoWingChain C n
  let O := Q.disk i
  O.arcPoint s '' Icc (O.arcPos s (Q.pos (tag i.castSucc s))) (O.arcPos s (Q.pos (tag i.succ s)))

theorem mem_arc_iff :
    p ∈ arc C n i s ↔
      let Q := twoWingChain C n
      let O := Q.disk i
      p ∈ O.circle ∧ O.arcPos s p ∈
        Icc (O.arcPos s (Q.pos (tag i.castSucc s))) (O.arcPos s (Q.pos (tag i.succ s))) := by
  dsimp only
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ Ioc (-π) π :=
      ⟨(Complex.neg_pi_lt_arg _).trans_le ht.1, ht.2.trans (Complex.arg_le_pi _)⟩
    refine ⟨Disk.arcPoint_mem_circle _ _ _, ?_⟩
    rwa [Disk.arcPos_arcPoint _ _ ht']
  · rintro ⟨hp, ht⟩
    exact ⟨_, ht, Disk.arcPoint_arcPos _ s hp⟩

theorem entrance_mem_arc (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    (twoWingChain C n).pos (tag i.castSucc s) ∈ arc C n i s :=
  (mem_arc_iff C).mpr ⟨(twoWingChain C n).entrance_on i s,
    left_mem_Icc.mpr ((twoWingChain C n).ordered i s)⟩

theorem exit_mem_arc (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    (twoWingChain C n).pos (tag i.succ s) ∈ arc C n i s :=
  (mem_arc_iff C).mpr ⟨(twoWingChain C n).exit_on i s,
    right_mem_Icc.mpr ((twoWingChain C n).ordered i s)⟩

theorem arc_left (i : Fin (wingCount R n)) (s : Side) :
    arc C n (leftDisk i) s = mirrorPoint '' CappedWing.arc C n i.rev s := by
  have hc := (CappedWing.pencil C n i.rev).chords.2.center_height
  dsimp only [arc, CappedWing.arc]
  rw [disk_left, leftDisk_castSucc, leftDisk_succ, pos_left, pos_left, Fin.rev_castSucc,
    Fin.rev_succ, mirrorDisk_arcPos s hc (CappedWing.exit_on C n i.rev s)
      (CappedWing.pos_height C n _ s), mirrorDisk_arcPos s hc (CappedWing.entrance_on C n i.rev s)
      (CappedWing.pos_height C n _ s), mirrorPoint_arc]

theorem arc_root (n : ℕ) (s : Side) :
    arc C n (rootIndex _) s = gateArc (rootDisk R) (rootLeftGate R) (rootRightGate R) s := by
  dsimp only [arc]
  rw [disk_root, rootIndex_castSucc, rootIndex_succ, pos_left, pos_right, Fin.rev_last,
    CappedWing.pos_zero, ← PlanarGate.mirror_endpoint]
  rfl

theorem arc_right (i : Fin (wingCount R n)) (s : Side) :
    arc C n (rightDisk i) s = CappedWing.arc C n i s := by
  dsimp only [arc]
  rw [disk_right, rightDisk_castSucc, rightDisk_succ, pos_right, pos_right]
  rfl

theorem iUnion_arc (n : ℕ) (s : Side) : (⋃ i, arc C n i s) = fullRail C n s := by
  rw [fullRail_eq, image_iUnion]
  ext p
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    cases i using diskCases with
    | left k => exact Or.inr (Or.inl ⟨k.rev, arc_left C k s ▸ hi⟩)
    | root => exact Or.inl (arc_root C n s ▸ hi)
    | right k => exact Or.inr (Or.inr ⟨k, arc_right C k s ▸ hi⟩)
  · rintro (hr | ⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨rootIndex _, by rwa [arc_root]⟩
    · exact ⟨leftDisk k.rev, by rwa [arc_left, Fin.rev_rev]⟩
    · exact ⟨rightDisk k, by rwa [arc_right]⟩

theorem arc_subset_fullRail (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    arc C n i s ⊆ fullRail C n s := by
  rw [← iUnion_arc C n s]
  exact subset_iUnion (fun j => arc C n j s) i

theorem iUnion_arcs (n : ℕ) : (⋃ i, ⋃ s, arc C n i s) = railCurve C n := by
  rw [iUnion_comm]
  simp_rw [iUnion_arc]
  rw [iUnion_shortSide 0]
  rfl

private theorem meeting_at_axis (hl : p ∈ mirrorPoint '' rightRail C n s)
    (hr : p ∈ rightRail C n s) : p ∈ rootHalf R s := by
  have he : p ∈ rightRail C n s ∩ mirrorPoint '' rightRail C n s := ⟨hr, hl⟩
  rw [rightRail_inter_mirror, ite_eq_left rfl, mem_singleton_iff] at he
  exact he.symm ▸ rootStart_mem_rootHalf R s

private theorem root_right_join {k : Fin (wingCount R n)}
    (hr : p ∈ arc C n (rootIndex _) s) (hk : p ∈ arc C n (rightDisk k) s) :
    k = 0 ∧ p = (twoWingChain C n).pos (tag (rootIndex (wingCount R n)).succ s) := by
  rw [arc_root, rootDisk_halves] at hr
  rw [arc_right] at hk
  rw [rootIndex_succ, pos_right, CappedWing.pos_zero, ← rootHalf_inter_arc_iff C]
  refine ⟨?_, hk⟩
  rcases hr with ⟨q, hq, rfl⟩ | h
  · exact meeting_at_axis C ⟨q, Or.inl hq, rfl⟩ (Or.inr (mem_iUnion.mpr ⟨k, hk⟩))
  · exact h

private theorem left_root_join {k : Fin (wingCount R n)}
    (hk : p ∈ arc C n (leftDisk k) s) (hr : p ∈ arc C n (rootIndex _) s) :
    k = Fin.last _ ∧ p = (twoWingChain C n).pos (tag (rootIndex (wingCount R n)).castSucc s) := by
  rw [arc_left, mirrorPoint_involutive.image_eq_preimage_symm, mem_preimage, ← arc_right C] at hk
  have hm : mirrorPoint p ∈ arc C n (rootIndex _) s := by
    have he : mirrorPoint '' arc C n (rootIndex _) s = arc C n (rootIndex _) s := by
      rw [arc_root, rootDisk_halves, image_union, mirrorPoint_involutive.leftInverse.image_image,
        union_comm]
    exact he ▸ mem_image_of_mem mirrorPoint hr
  obtain ⟨hi, hp⟩ := root_right_join C hm hk
  rw [Fin.rev_eq_iff, Fin.rev_zero] at hi
  rw [rootIndex_succ, pos_right] at hp
  rw [rootIndex_castSucc, pos_left, Fin.rev_last, ← hp, mirrorPoint_mirrorPoint]
  exact ⟨hi, rfl⟩

private theorem left_lt_root {m : ℕ} (k : Fin m) : leftDisk k < rootIndex m := k.isLt

private theorem root_lt_right {m : ℕ} (k : Fin m) : rootIndex m < rightDisk k :=
  (Fin.natAdd_lt_natAdd_iff m).mpr k.succ_pos

theorem shared_arc (hij : i < j) (hp : p ∈ arc C n i s) (hq : p ∈ arc C n j s) :
    p = (twoWingChain C n).pos (tag i.succ s) ∧
    p = (twoWingChain C n).pos (tag j.castSucc s) ∧
    label C n (tag i.succ s) = label C n (tag j.castSucc s) ∧ j.val ≤ i.val + 2 := by
  cases i using diskCases with
  | left k =>
    cases j using diskCases with
    | left l =>
      rw [arc_left, mirrorPoint_involutive.image_eq_preimage_symm, mem_preimage] at hp hq
      have hkl := Fin.rev_strictAnti (show k < l from hij)
      obtain ⟨hl, hk, he⟩ := (CappedWing.arc_eq_iff C hkl hq hp).mp rfl
      rw [leftDisk_succ, leftDisk_castSucc, pos_left, pos_left, label_left, label_left,
        Fin.rev_succ, Fin.rev_castSucc, ← hk, ← hl, mirrorPoint_mirrorPoint,
        CappedWing.remaining, CappedWing.remaining, he]
      have hg := CappedWing.shared_arc_gap C hkl hq hp
      rw [Fin.val_rev, Fin.val_rev] at hg
      exact ⟨rfl, rfl, rfl, by change l.val ≤ k.val + 2; omega⟩
    | root =>
      obtain ⟨rfl, he⟩ := left_root_join C hp hq
      exact ⟨he, he, rfl, by simp [rootIndex, leftDisk, wingCount]⟩
    | right l =>
      have hr : p ∈ arc C n (rootIndex _) s := by
        rw [arc_root, rootDisk_halves]
        rw [arc_left] at hp
        rw [arc_right] at hq
        obtain ⟨q, hq', rfl⟩ := hp
        exact Or.inr (meeting_at_axis C ⟨q, Or.inr (mem_iUnion.mpr ⟨_, hq'⟩), rfl⟩
          (Or.inr (mem_iUnion.mpr ⟨_, hq⟩)))
      obtain ⟨rfl, ha⟩ := left_root_join C hp hr
      obtain ⟨rfl, hb⟩ := root_right_join C hr hq
      exact ⟨ha, hb, (label_edge_eq_iff C n (.rail (rootIndex _) s)).mpr (ha.symm.trans hb),
        by simp [leftDisk, rightDisk, wingCount]⟩
  | root =>
    cases j using diskCases with
    | left l => exact ((left_lt_root l).not_gt hij).elim
    | root => exact (lt_irrefl _ hij).elim
    | right l =>
      obtain ⟨rfl, he⟩ := root_right_join C hp hq
      exact ⟨he, he, rfl, by simp [rootIndex, rightDisk]⟩
  | right k =>
    cases j using diskCases with
    | left l => exact (((left_lt_root l).trans (root_lt_right k)).not_gt hij).elim
    | root => exact ((root_lt_right k).not_gt hij).elim
    | right l =>
      rw [arc_right] at hp hq
      have hkl := Fin.succ_lt_succ_iff.mp ((Fin.natAdd_lt_natAdd_iff _).mp hij)
      obtain ⟨hk, hl, he⟩ := (CappedWing.arc_eq_iff C hkl hp hq).mp rfl
      rw [rightDisk_succ, rightDisk_castSucc, pos_right, pos_right, label_right, label_right,
        CappedWing.remaining, CappedWing.remaining, he]
      have hg := CappedWing.shared_arc_gap C hkl hp hq
      exact ⟨hk, hl, rfl, by simp only [rightDisk, Fin.val_natAdd, Fin.val_succ]; omega⟩

variable {a b : Fin (wingCount R n + wingCount R n + 2)}

theorem pos_of_label_eq (s : Side) (hab : a ≤ b)
    (he : label C n (tag a s) = label C n (tag b s)) :
    (twoWingChain C n).pos (tag a s) = (twoWingChain C n).pos (tag b s) := by
  induction b using Fin.induction with
  | zero => rw [le_antisymm hab (Fin.zero_le a)]
  | succ k ih =>
    rcases hab.eq_or_lt with h | h
    · rw [h]
    have hk := Fin.le_castSucc_iff.mpr h
    have hl := le_antisymm (label_mono C n s hk)
      ((label_mono C n s k.castSucc_lt_succ.le).trans_eq he.symm)
    exact (ih hk hl).trans ((label_edge_eq_iff C n (.rail k s)).mp (hl.symm.trans he))

theorem arc_eq_iff (hij : i < j) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s) :
    p = q ↔ p = (twoWingChain C n).pos (tag i.succ s) ∧
      q = (twoWingChain C n).pos (tag j.castSucc s) ∧
      label C n (tag i.succ s) = label C n (tag j.castSucc s) := by
  constructor
  · rintro rfl
    obtain ⟨hl, hr, he, _⟩ := shared_arc C hij hp hq
    exact ⟨hl, hr, he⟩
  · rintro ⟨hl, hr, he⟩
    exact hl.trans ((pos_of_label_eq C s (Fin.succ_le_castSucc_iff.mpr hij) he).trans hr.symm)

theorem arc_axis_iff (hn : 0 < n) :
    p ∈ arc C n i s ∧ y p = 0 ↔
      (i = 0 ∧ p = leftTerminal R n) ∨ (i = Fin.last _ ∧ p = rightTerminal R n) := by
  constructor
  · rintro ⟨hp, hy⟩
    cases i using diskCases with
    | left k =>
      rw [arc_left] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hk, hq'⟩ := (CappedWing.arc_axis_iff C hn hq).mp hy
      rw [Fin.rev_eq_iff, Fin.rev_last] at hk
      exact Or.inl ⟨hk.symm ▸ rfl, congrArg mirrorPoint hq'⟩
    | root =>
      rw [arc_root, rootDisk_halves] at hp
      rcases hp with ⟨q, hq, rfl⟩ | hq
      · exact ((rootHalf_height_pos hq).ne' ((s.height_eq_zero_iff q).mpr hy)).elim
      · exact ((rootHalf_height_pos hq).ne' ((s.height_eq_zero_iff p).mpr hy)).elim
    | right k =>
      rw [arc_right] at hp
      obtain ⟨rfl, he⟩ := (CappedWing.arc_axis_iff C hn hp).mp hy
      exact Or.inr ⟨rfl, he⟩
  · have ht := (CappedWing.terminal_mem_arc_iff C hn (Fin.last _) s).mpr rfl
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨?_, leftTerminal_axis C n⟩
      change leftTerminal R n ∈ arc C n (leftDisk (0 : Fin (wingCount R n))) s
      rw [arc_left, Fin.rev_zero]
      exact mem_image_of_mem mirrorPoint ht
    · refine ⟨?_, rightTerminal_axis C n⟩
      exact (arc_right C (Fin.last _) s).symm ▸ ht

theorem leftTerminal_mem_arc_iff (hn : 0 < n) (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) : leftTerminal R n ∈ arc C n i s ↔ i = 0 := by
  have hne := (leftTerminal_lt_rightTerminal C n).ne
  have h : leftTerminal R n ≠ rightTerminal R n := fun he => hne (congrArg x he)
  simpa only [leftTerminal_axis C n, and_true, h, and_false, or_false] using
    (arc_axis_iff C hn (i := i) (s := s) (p := leftTerminal R n))

theorem rightTerminal_mem_arc_iff (hn : 0 < n) (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) : rightTerminal R n ∈ arc C n i s ↔ i = Fin.last _ := by
  have hne := (leftTerminal_lt_rightTerminal C n).ne
  have h : rightTerminal R n ≠ leftTerminal R n := fun he => hne (congrArg x he.symm)
  simpa only [rightTerminal_axis C n, and_true, h, and_false, false_or] using
    (arc_axis_iff C hn (i := i) (s := s) (p := rightTerminal R n))

theorem opposite_arc_eq_iff (hn : 0 < n) (hp : p ∈ arc C n i upper) (hq : q ∈ arc C n j lower) :
    p = q ↔ (i = 0 ∧ j = 0 ∧ p = leftTerminal R n ∧ q = leftTerminal R n) ∨
      (i = Fin.last _ ∧ j = Fin.last _ ∧ p = rightTerminal R n ∧ q = rightTerminal R n) := by
  constructor
  · rintro rfl
    have he : p ∈ fullRail C n upper ∩ fullRail C n lower :=
      ⟨arc_subset_fullRail C i upper hp, arc_subset_fullRail C j lower hq⟩
    rw [fullRail_inter C hn, mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨(leftTerminal_mem_arc_iff C hn i upper).mp hp,
        (leftTerminal_mem_arc_iff C hn j lower).mp hq, rfl, rfl⟩
    · exact Or.inr ⟨(rightTerminal_mem_arc_iff C hn i upper).mp hp,
        (rightTerminal_mem_arc_iff C hn j lower).mp hq, rfl, rfl⟩
  · rintro (⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩) <;> rfl

end DelaunayStretch.LowerBound.TwoWingChain
