module

public import DelaunayStretch.LowerBound.GateLabels
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Ladder Side

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}
  {i j : Fin (wingCount R n + wingCount R n + 1)} {s : Side} {p : Pt}

theorem disjoint_openDisk_railCurve (hn : 0 < n) (i : Fin (wingCount R n + wingCount R n + 1)) :
    Disjoint ((twoWingChain C n).disk i).openDisk (railCurve C n) :=
  (disjoint_interior_diskUnion_railCurve C hn).mono_left
    (Metric.ball_subset_interior_closedBall.trans
      (interior_mono ((twoWingChain C n).closedDisk_subset_diskUnion i)))

theorem circle_inter_railCurve (hn : 0 < n) (i : Fin (wingCount R n + wingCount R n + 1)) :
    ((twoWingChain C n).disk i).circle ∩ railCurve C n = ⋃ s, arc C n i s := by
  refine Subset.antisymm (fun p hp => ?_) (iUnion_subset fun s p hp => ?_)
  · exact (mem_iUnion_arc_of_mem_circle_iff C hp.1).mpr fun j _ hj =>
      disjoint_left.mp (disjoint_openDisk_railCurve C hn j) hj hp.2
  · exact ⟨((mem_arc_iff C).mp hp).1,
      fullRail_subset_railCurve C n s (arc_subset_fullRail C i s hp)⟩

def sampleAngle (n m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side)
    (k : Fin (m + 1)) : ℝ :=
  let Q := twoWingChain C n
  let O := Q.disk i
  let a := O.arcPos s (Q.pos (tag i.castSucc s))
  let b := O.arcPos s (Q.pos (tag i.succ s))
  a + k.val * ((b - a) / m)

def railSample (n m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side)
    (k : Fin (m + 1)) : Pt :=
  ((twoWingChain C n).disk i).arcPoint s (sampleAngle C n m i s k)

theorem sampleAngle_zero (m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    sampleAngle C n m i s 0 =
      ((twoWingChain C n).disk i).arcPos s ((twoWingChain C n).pos (tag i.castSucc s)) := by
  simp only [sampleAngle, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]

theorem sampleAngle_last (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    sampleAngle C n m i s (Fin.last m) =
      ((twoWingChain C n).disk i).arcPos s ((twoWingChain C n).pos (tag i.succ s)) := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  simp only [sampleAngle, Fin.val_last, mul_div_cancel₀ _ hm', add_sub_cancel]

theorem sampleAngle_mono (m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    Monotone (sampleAngle C n m i s) := by
  intro k l hkl
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_def.mp hkl))
    (div_nonneg (sub_nonneg.mpr ((twoWingChain C n).ordered i s)) (Nat.cast_nonneg m))) _

theorem sampleAngle_strictMono (hm : 0 < m) (h : 0 < (twoWingChain C n).rail i s) :
    StrictMono (sampleAngle C n m i s) := by
  rw [DiskChain.rail, mul_pos_iff_of_pos_left ((twoWingChain C n).disk i).radius_pos] at h
  intro k l hkl
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hkl))
    (div_pos h (Nat.cast_pos.mpr hm))) _

theorem sampleAngle_mem (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side)
    (k : Fin (m + 1)) :
    let Q := twoWingChain C n
    let O := Q.disk i
    sampleAngle C n m i s k ∈
      Icc (O.arcPos s (Q.pos (tag i.castSucc s))) (O.arcPos s (Q.pos (tag i.succ s))) := by
  have h := sampleAngle_mono C m i s
  exact ⟨(sampleAngle_zero C m i s).symm.trans_le (h (Fin.zero_le k)),
    (h (Fin.le_last k)).trans_eq (sampleAngle_last C hm i s)⟩

theorem railSample_mem_arc (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side)
    (k : Fin (m + 1)) : railSample C n m i s k ∈ arc C n i s :=
  ⟨_, sampleAngle_mem C hm i s k, rfl⟩

theorem arcPos_railSample (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side)
    (k : Fin (m + 1)) :
    ((twoWingChain C n).disk i).arcPos s (railSample C n m i s k) = sampleAngle C n m i s k := by
  obtain ⟨hl, hu⟩ := sampleAngle_mem C hm i s k
  exact Disk.arcPos_arcPoint _ _ ⟨(Complex.neg_pi_lt_arg _).trans_le hl,
    hu.trans (Complex.arg_le_pi _)⟩

theorem railSample_zero (m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    railSample C n m i s 0 = (twoWingChain C n).pos (tag i.castSucc s) := by
  rw [railSample, sampleAngle_zero, Disk.arcPoint_arcPos _ _ ((twoWingChain C n).entrance_on i s)]

theorem railSample_last (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    railSample C n m i s (Fin.last m) = (twoWingChain C n).pos (tag i.succ s) := by
  rw [railSample, sampleAngle_last C hm, Disk.arcPoint_arcPos _ _ ((twoWingChain C n).exit_on i s)]

theorem arcPos_railSample_step (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) (k : Fin m) :
    let Q := twoWingChain C n
    let O := Q.disk i
    O.arcPos s (railSample C n m i s k.succ) - O.arcPos s (railSample C n m i s k.castSucc) =
      (O.arcPos s (Q.pos (tag i.succ s)) - O.arcPos s (Q.pos (tag i.castSucc s))) / m := by
  dsimp only
  rw [arcPos_railSample C hm, arcPos_railSample C hm]
  simp only [sampleAngle, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    add_one_mul, add_sub_add_left_eq_sub, add_sub_cancel_left]

def arcSamples (n m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) : Finset Pt :=
  Finset.univ.image (railSample C n m i s)

def circleSamples (n m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) : Finset Pt :=
  Finset.univ.biUnion (arcSamples C n m i)

def railSamples (n m : ℕ) : Finset Pt := Finset.univ.biUnion (circleSamples C n m)

theorem mem_arcSamples_iff :
    p ∈ arcSamples C n m i s ↔ ∃ k, railSample C n m i s k = p := by
  simp only [arcSamples, Finset.mem_image, Finset.mem_univ, true_and]

theorem mem_circleSamples_iff :
    p ∈ circleSamples C n m i ↔ ∃ s, p ∈ arcSamples C n m i s := by
  simp only [circleSamples, Finset.mem_biUnion, Finset.mem_univ, true_and]

theorem mem_railSamples_iff :
    p ∈ railSamples C n m ↔ ∃ i, p ∈ circleSamples C n m i := by
  simp only [railSamples, Finset.mem_biUnion, Finset.mem_univ, true_and]

theorem arcSamples_subset_arc (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) : (arcSamples C n m i s : Set Pt) ⊆ arc C n i s := by
  intro p hp
  obtain ⟨k, rfl⟩ := (mem_arcSamples_iff C).mp hp
  exact railSample_mem_arc C hm i s k

theorem arcSamples_subset_circleSamples (m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) : arcSamples C n m i s ⊆ circleSamples C n m i :=
  fun _ hp => (mem_circleSamples_iff C).mpr ⟨s, hp⟩

theorem circleSamples_subset_railSamples (m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) :
    circleSamples C n m i ⊆ railSamples C n m :=
  fun _ hp => (mem_railSamples_iff C).mpr ⟨i, hp⟩

theorem railSample_mem_circleSamples (m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) (k : Fin (m + 1)) : railSample C n m i s k ∈ circleSamples C n m i :=
  arcSamples_subset_circleSamples C m i s ((mem_arcSamples_iff C).mpr ⟨k, rfl⟩)

theorem railSample_mem_railSamples (m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) (k : Fin (m + 1)) : railSample C n m i s k ∈ railSamples C n m :=
  circleSamples_subset_railSamples C m i (railSample_mem_circleSamples C m i s k)

theorem circleSamples_subset_circle (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1)) :
    (circleSamples C n m i : Set Pt) ⊆ ((twoWingChain C n).disk i).circle := by
  intro p hp
  obtain ⟨s, hs⟩ := (mem_circleSamples_iff C).mp hp
  exact ((mem_arc_iff C).mp (arcSamples_subset_arc C hm i s hs)).1

theorem railSamples_subset_railCurve (hm : 0 < m) :
    (railSamples C n m : Set Pt) ⊆ railCurve C n := by
  intro p hp
  obtain ⟨i, hi⟩ := (mem_railSamples_iff C).mp hp
  obtain ⟨s, hs⟩ := (mem_circleSamples_iff C).mp hi
  exact fullRail_subset_railCurve C n s (arc_subset_fullRail C i s
    (arcSamples_subset_arc C hm i s hs))

theorem entrance_mem_arcSamples (m : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    (twoWingChain C n).pos (tag i.castSucc s) ∈ arcSamples C n m i s :=
  (mem_arcSamples_iff C).mpr ⟨0, railSample_zero C m i s⟩

theorem exit_mem_arcSamples (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    (twoWingChain C n).pos (tag i.succ s) ∈ arcSamples C n m i s :=
  (mem_arcSamples_iff C).mpr ⟨Fin.last m, railSample_last C hm i s⟩

theorem pos_tag_mem_railSamples (hm : 0 < m) (a : Fin (wingCount R n + wingCount R n + 2))
    (s : Side) : (twoWingChain C n).pos (tag a s) ∈ railSamples C n m := by
  cases a using Fin.cases with
  | zero =>
    exact (railSample_zero C m (n := n) 0 s) ▸ railSample_mem_railSamples C m 0 s 0
  | succ i =>
    rw [← railSample_last C hm i s]
    exact railSample_mem_railSamples C m i s (Fin.last m)

theorem railSample_injective (hm : 0 < m) (h : 0 < (twoWingChain C n).rail i s) :
    Function.Injective (railSample C n m i s) := by
  intro k l he
  apply (sampleAngle_strictMono C hm h).injective
  rw [← arcPos_railSample C hm i s k, ← arcPos_railSample C hm i s l, he]

theorem card_arcSamples (hm : 0 < m) (h : 0 < (twoWingChain C n).rail i s) :
    (arcSamples C n m i s).card = m + 1 := by
  rw [arcSamples, Finset.card_image_of_injective _ (railSample_injective C hm h), Finset.card_fin]

private theorem opposite_mem_arcSamples (hn : 0 < n) (hm : 0 < m)
    (hp : p ∈ arc C n i upper) (hq : p ∈ arc C n j lower) :
    p ∈ arcSamples C n m i upper ∧ p ∈ arcSamples C n m j lower := by
  rcases (opposite_arc_eq_iff C hn hp hq).mp rfl with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
  · exact ⟨entrance_mem_arcSamples C m 0 upper, entrance_mem_arcSamples C m 0 lower⟩
  · have hv (s : Side) : rightTerminal R n ∈ arcSamples C n m (Fin.last _) s := by
      simpa only [Fin.succ_last, tag_last, twoWingChain_sink] using
        exit_mem_arcSamples C hm (n := n) (Fin.last _) s
    exact ⟨hv upper, hv lower⟩

theorem arc_inter_railSamples (hn : 0 < n) (hm : 0 < m)
    (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    arc C n i s ∩ (railSamples C n m : Set Pt) = (arcSamples C n m i s : Set Pt) := by
  refine Subset.antisymm (fun p hp => ?_) (subset_inter (arcSamples_subset_arc C hm i s)
    (fun _ h => circleSamples_subset_railSamples C m i (arcSamples_subset_circleSamples C m i s h)))
  obtain ⟨j, hj⟩ := (mem_railSamples_iff C).mp hp.2
  obtain ⟨t, ht⟩ := (mem_circleSamples_iff C).mp hj
  have hq := arcSamples_subset_arc C hm j t ht
  by_cases hst : s = t
  · subst t
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [((arc_eq_iff C hij hp.1 hq).mp rfl).1]
      exact exit_mem_arcSamples C hm i s
    · exact ht
    · rw [((arc_eq_iff C hji hq hp.1).mp rfl).2.1]
      exact entrance_mem_arcSamples C m i s
  cases s <;> cases t
  · exact (hst rfl).elim
  · exact (opposite_mem_arcSamples C hn hm hp.1 hq).1
  · exact (opposite_mem_arcSamples C hn hm hq hp.1).2
  · exact (hst rfl).elim

theorem disjoint_openDisk_railSamples (hn : 0 < n) (hm : 0 < m)
    (i : Fin (wingCount R n + wingCount R n + 1)) :
    Disjoint ((twoWingChain C n).disk i).openDisk (railSamples C n m : Set Pt) :=
  (disjoint_openDisk_railCurve C hn i).mono_right (railSamples_subset_railCurve C hm)

theorem circle_inter_railSamples (hn : 0 < n) (hm : 0 < m)
    (i : Fin (wingCount R n + wingCount R n + 1)) :
    ((twoWingChain C n).disk i).circle ∩ (railSamples C n m : Set Pt) =
      (circleSamples C n m i : Set Pt) := by
  rw [← inter_eq_self_of_subset_right (railSamples_subset_railCurve C hm (n := n)),
    ← inter_assoc, circle_inter_railCurve C hn, iUnion_inter]
  simp_rw [arc_inter_railSamples C hn hm]
  ext p
  simp only [mem_iUnion, Finset.mem_coe, mem_circleSamples_iff]

variable {E : Set Pt}

theorem disjoint_openDisk_railSamples_union (hn : 0 < n) (hm : 0 < m)
    (hE : Disjoint (twoWingChain C n).diskUnion E) (i : Fin (wingCount R n + wingCount R n + 1)) :
    Disjoint ((twoWingChain C n).disk i).openDisk ((railSamples C n m : Set Pt) ∪ E) :=
  disjoint_union_right.mpr ⟨disjoint_openDisk_railSamples C hn hm i,
    hE.mono_left (Metric.ball_subset_closedBall.trans
      ((twoWingChain C n).closedDisk_subset_diskUnion i))⟩

theorem circle_inter_railSamples_union (hn : 0 < n) (hm : 0 < m)
    (hE : Disjoint (twoWingChain C n).diskUnion E) (i : Fin (wingCount R n + wingCount R n + 1)) :
    ((twoWingChain C n).disk i).circle ∩ ((railSamples C n m : Set Pt) ∪ E) =
      (circleSamples C n m i : Set Pt) := by
  have hd : Disjoint ((twoWingChain C n).disk i).circle E :=
    hE.mono_left (Metric.sphere_subset_closedBall.trans
      ((twoWingChain C n).closedDisk_subset_diskUnion i))
  rw [inter_union_distrib_left, circle_inter_railSamples C hn hm, hd.inter_eq, union_empty]

theorem boundarySites_railSamples_union (hn : 0 < n) (hm : 0 < m) {T : Finset Pt}
    (hT : Disjoint (twoWingChain C n).diskUnion (T : Set Pt))
    (i : Fin (wingCount R n + wingCount R n + 1)) :
    ((twoWingChain C n).disk i).boundarySites (railSamples C n m ∪ T) =
      (circleSamples C n m i : Set Pt) := by
  rw [Disk.boundarySites, Finset.coe_union, inter_comm, circle_inter_railSamples_union C hn hm hT]

end DelaunayStretch.LowerBound.TwoWingChain
