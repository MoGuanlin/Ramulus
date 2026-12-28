module

public import DelaunayStretch.LowerBound.UpperRailSupport
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)
  {s : Side} {B : ℝ} {p : Pt}

theorem sub_center_of_isMaxOn_normalValue {K : Set Pt} {O : Disk}
    (hO : O.closedDisk ⊆ K) (hp : p ∈ O.circle) (hm : IsMaxOn (normalValue R s B) K p) :
    p - O.center = O.radius • railNormal s B := by
  have hd := (O.mem_circle p).mp hp
  have hq := (O.mem_circle _).mp (O.arcPoint_mem_circle s (π / 2 - B))
  have h : normalValue R s B (O.arcPoint s (π / 2 - B)) ≤ normalValue R s B p :=
    hm (hO hq.le)
  rw [normalValue_arcPoint, sub_sub_cancel, sub_self, cos_zero, mul_one,
    ← le_sub_iff_add_le', normalValue_sub] at h
  have he := (real_inner_le_norm (p - O.center) (railNormal s B)).antisymm
    (by rw [norm_railNormal, mul_one, ← dist_eq_norm, hd]; exact h)
  simpa only [norm_railNormal, one_smul, ← dist_eq_norm, hd] using inner_eq_norm_mul_iff_real.mp he

namespace TwoWingChain

theorem not_isMaxOn_normalValue_gate (n : ℕ) (s : Side) (B : ℝ)
    (j : Fin (wingCount R n + wingCount R n)) (t : Side) :
    ¬ IsMaxOn (normalValue R s B) (twoWingChain C n).diskUnion
      ((twoWingChain C n).pos (.gate j t)) := by
  intro hm
  let Q := twoWingChain C n
  have ha := sub_center_of_isMaxOn_normalValue (Q.closedDisk_subset_diskUnion j.castSucc)
    (Q.gate_on j t).1 hm
  have hb := sub_center_of_isMaxOn_normalValue (Q.closedDisk_subset_diskUnion j.succ)
    (Q.gate_on j t).2 hm
  apply (proper_crossing C n j).1.ne
  rw [dist_comm, dist_eq_norm, ← sub_sub_sub_cancel_left _ _ (Q.pos (.gate j t)),
    ha, hb, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_railNormal, mul_one]

end TwoWingChain

namespace CappedWing

variable {i : Fin (wingCount R n)}

theorem normalValue_entrance_lt (hm : IsMaxOn (normalValue R s B) (twoWingChain C n).diskUnion p)
    (i : Fin (wingCount R n)) (t : Side) :
    normalValue R s B (pos C n i.castSucc t) < normalValue R s B p := by
  have h := TwoWingChain.not_isMaxOn_normalValue_gate C n s B (Fin.natAdd (wingCount R n) i) t
  rw [TwoWingChain.pos_gate, TwoWingChain.gate_right, ← pos_gate] at h
  exact lt_of_not_ge fun he => h fun _ hq => (hm hq).trans he

theorem arcPos_mem_interior_of_isMaxOn (hi : i < Fin.last _) {t : Side}
    (hp : p ∈ arc C n i t) (hm : IsMaxOn (normalValue R s B) (twoWingChain C n).diskUnion p) :
    (disk C n i).arcPos t p ∈ interior (arcInterval C n i t) := by
  have hne (j : Fin (wingCount R n)) : p ≠ pos C n j.castSucc t :=
    ne_of_apply_ne _ (normalValue_entrance_lt C hm j t).ne'
  rw [arcInterval, interior_Icc]
  refine ⟨entrance_arcPos_lt C hp (hne i), arcPos_lt_exit C hp ?_⟩
  cases i using Fin.lastCases with
  | last => exact (lt_irrefl _ hi).elim
  | cast j => rw [← Fin.castSucc_succ]; exact hne j.succ

theorem switch_arcInterval (j : Fin n) (s : Side) :
    let A := switchRailArc R j s
    arcInterval C n (switchIndex R j) s = Icc (π / 2 - A.start) (π / 2 - A.finish) := by
  obtain ⟨ha, hb⟩ := switchDisk_arcPos R j s
  dsimp only [arcInterval]
  rw [(switch_occurrence C j).2, pos_gate, gate_switch,
    switchIndex_succ, pos_gate, gate_restart, ha, hb]

theorem strictAntiOn_first_switch_lower (hn : 0 < n) :
    let j := switchIndex R ⟨0, hn⟩
    StrictAntiOn (fun t => normalValue R lower 1.08 ((disk C n j).arcPoint lower t))
      (arcInterval C n j lower) := by
  have he : switchRailArc R (⟨0, hn⟩ : Fin n) lower = R.switchArc := by
    simpa [shortSide] using switchRailArc_long R (⟨0, hn⟩ : Fin n)
  dsimp only
  rw [switch_arcInterval, he]
  apply strictAntiOn_normalValue_arcPoint
  rintro t ⟨hl, hu⟩
  constructor <;> linarith only [hl, hu, R.switch_angles.1.2, R.switch_angles.2.1, pi_gt_three]

theorem lower_normalValue_lt_of_first_switch (hn : 0 < n) {q : Pt}
    (hq : q ∈ arc C n (switchIndex R ⟨0, hn⟩) lower)
    (hm : IsMaxOn (normalValue R lower 1.08) (twoWingChain C n).diskUnion p) :
    normalValue R lower 1.08 q < normalValue R lower 1.08 p := by
  obtain ⟨hc, ht⟩ := (mem_arc_iff C).mp hq
  have h := (strictAntiOn_first_switch_lower C hn).antitoneOn
    (left_mem_Icc.mpr (ordered C n _ lower)) ht ht.1
  rw [Disk.arcPoint_arcPos _ lower hc, Disk.arcPoint_arcPos _ lower (entrance_on C n _ lower)] at h
  exact h.trans_lt (normalValue_entrance_lt C hm _ lower)

theorem lower_normalValue_lt_start_of_tail (hn : 0 < n) (hi : switchIndex R ⟨0, hn⟩ < i)
    (hp : p ∈ arc C n i lower) : normalValue R lower 1.08 p < sin 1.08 := by
  have hj := Fin.succ_le_castSucc_iff.mpr hi
  rw [switchIndex_succ, Fin.castSucc_le_castSucc_iff] at hj
  have hd := (le_add_of_nonneg_left dist_nonneg).trans_lt
    (dist_through_arc_first_switch_lt C hn hj hp)
  have hy := (abs_lt.mp ((abs_y_sub_le_dist _ _).trans_lt hd)).1
  rw [rightTerminal_axis C n] at hy
  rw [normalValue_lower]
  exact lower_support_lt_start (arc_x_lt C hn hp).le (by linarith only [hy, R.y₀_mem.1])

theorem initial_lower_angle (hn : 0 < n) (hi : i < switchIndex R ⟨0, hn⟩) {t : ℝ}
    (ht : t ∈ arcInterval C n i lower) : π / 2 - t ∈ Ioo (0.87 : ℝ) 1.82 := by
  obtain ⟨θ, hθ, z, hz, he⟩ := initial_angle C hn hi ht
  rw [he, railAngle, sideSign, neg_one_mul, ← sub_eq_add_neg]
  exact (C.initial_angles hθ hz.le).2

theorem initial_lower_angle_of_isMaxOn (hn : 0 < n) (hi : i < switchIndex R ⟨0, hn⟩)
    (hp : p ∈ arc C n i lower)
    (hm : IsMaxOn (normalValue R lower 1.08) (twoWingChain C n).diskUnion p) :
    π / 2 - (disk C n i).arcPos lower p = 1.08 := by
  obtain ⟨hc, ht⟩ := (mem_arc_iff C).mp hp
  have hO := (twoWingChain C n).closedDisk_subset_diskUnion (TwoWingChain.rightDisk i)
  rw [TwoWingChain.disk_right] at hO
  have hr := sub_center_of_isMaxOn_normalValue hO hc hm
  rw [← Disk.arcPoint_arcPos _ lower hc, arcPoint_sub_center,
    smul_right_inj (disk C n i).radius_pos.ne'] at hr
  obtain ⟨hl, hu⟩ := initial_lower_angle C hn hi ht
  refine strictAntiOn_cos.injOn ?_ ?_ (congrArg x hr)
  · constructor <;> linarith only [hl, hu, pi_gt_three]
  · constructor <;> linarith only [pi_gt_three]

end CappedWing

namespace TwoWingChain

theorem lower_normalValue_lt_start_of_upper (hn : 0 < n) (hp : p ∈ rightRail C n upper) :
    normalValue R lower 1.08 p < sin 1.08 := by
  have hy : 0 ≤ y p := rightRail_height_nonneg C hn hp
  rw [normalValue_lower]
  exact lower_support_lt_start (rightRail_coordinate_bounds C hn hp).1.2.le
    (by linarith only [hy, R.y₀_mem.1])

theorem lower_normalValue_start_lt
    (hm : IsMaxOn (normalValue R lower 1.08) (twoWingChain C n).diskUnion p) :
    sin 1.08 < normalValue R lower 1.08 p := by
  have h := CappedWing.normalValue_entrance_lt C hm 0 lower
  rwa [Fin.castSucc_zero, CappedWing.pos_zero, rootRightGate_lower, ← rootStart_lower,
    normalValue_rootStart] at h

theorem cos_lower_support_pos : 0 < cos 1.08 :=
  cos_pos_of_mem_Ioo (by constructor <;> linarith only [pi_gt_three])

theorem lower_support_location (hn : 0 < n) (hp : p ∈ (twoWingChain C n).diskUnion)
    (hm : IsMaxOn (normalValue R lower 1.08) (twoWingChain C n).diskUnion p) :
    ∃ i < switchIndex R ⟨0, hn⟩,
      π / 2 - 1.08 ∈ interior (CappedWing.arcInterval C n i lower) ∧
      p = (CappedWing.disk C n i).arcPoint lower (π / 2 - 1.08) := by
  have hw := lower_normalValue_start_lt C hm
  obtain ⟨s, hs⟩ := mem_rightRail_of_isMaxOn_normalValue C hn cos_lower_support_pos hp hm
  cases s with
  | upper => exact (hw.not_gt (lower_normalValue_lt_start_of_upper C hn hs)).elim
  | lower =>
    rw [rightRail_lower_eq_iUnion] at hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    have hlt : i < switchIndex R ⟨0, hn⟩ := by
      rcases lt_trichotomy i (switchIndex R ⟨0, hn⟩) with h | rfl | h
      · exact h
      · exact (lt_irrefl _ (CappedWing.lower_normalValue_lt_of_first_switch C hn hi hm)).elim
      · exact (hw.not_gt (CappedWing.lower_normalValue_lt_start_of_tail C hn h hi)).elim
    refine ⟨i, hlt, ?_⟩
    rw [← CappedWing.initial_lower_angle_of_isMaxOn C hn hlt hi hm, sub_sub_cancel]
    exact ⟨CappedWing.arcPos_mem_interior_of_isMaxOn C (hlt.trans_le (Fin.le_last _)) hi hm,
      (Disk.arcPoint_arcPos _ lower ((CappedWing.mem_arc_iff C).mp hi).1).symm⟩

theorem exists_lower_support (hn : 0 < n) :
    ∃ i < switchIndex R ⟨0, hn⟩,
      π / 2 - 1.08 ∈ interior (CappedWing.arcInterval C n i lower) ∧
      IsMaxOn (normalValue R lower 1.08) (twoWingChain C n).diskUnion
        ((CappedWing.disk C n i).arcPoint lower (π / 2 - 1.08)) := by
  obtain ⟨s, p, hp, hm⟩ := exists_isMaxOn_normalValue C hn lower cos_lower_support_pos.le
  obtain ⟨i, hi, ht, he⟩ := lower_support_location C hn (rightRail_subset_diskUnion C n s hp) hm
  exact ⟨i, hi, ht, he ▸ hm⟩

variable (hn : 0 < n)

def lowerSupportIndex : Fin (wingCount R n) := (exists_lower_support C hn).choose

def lowerRightSupport : Pt :=
  (CappedWing.disk C n (lowerSupportIndex C hn)).arcPoint lower (π / 2 - 1.08)

def lowerLeftSupport : Pt := mirrorPoint (lowerRightSupport C hn)

theorem lowerSupportIndex_lt : lowerSupportIndex C hn < switchIndex R ⟨0, hn⟩ :=
  (exists_lower_support C hn).choose_spec.1

theorem lowerRightSupport_position :
    π / 2 - 1.08 ∈ interior (CappedWing.arcInterval C n (lowerSupportIndex C hn) lower) :=
  (exists_lower_support C hn).choose_spec.2.1

theorem lowerRightSupport_mem_arc :
    lowerRightSupport C hn ∈ CappedWing.arc C n (lowerSupportIndex C hn) lower :=
  mem_image_of_mem _ (interior_subset (lowerRightSupport_position C hn))

theorem lowerRightSupport_mem_rightRail : lowerRightSupport C hn ∈ rightRail C n lower :=
  Or.inr (mem_iUnion.mpr ⟨_, lowerRightSupport_mem_arc C hn⟩)

theorem lowerRight_support :
    lowerRightSupport C hn ∈ (twoWingChain C n).diskUnion ∧
      IsMaxOn (normalValue R lower 1.08) (twoWingChain C n).diskUnion (lowerRightSupport C hn) :=
  ⟨rightRail_subset_diskUnion C n lower (lowerRightSupport_mem_rightRail C hn),
    (exists_lower_support C hn).choose_spec.2.2⟩

theorem lowerRightSupport_arcPos :
    (CappedWing.disk C n (lowerSupportIndex C hn)).arcPos lower (lowerRightSupport C hn) =
      π / 2 - 1.08 := by
  rw [← CappedWing.initial_lower_angle_of_isMaxOn C hn (lowerSupportIndex_lt C hn)
    (lowerRightSupport_mem_arc C hn) (lowerRight_support C hn).2, sub_sub_cancel]

theorem lowerLeft_support :
    lowerLeftSupport C hn ∈ (twoWingChain C n).diskUnion ∧
      IsMaxOn (normalValue R lower (π - 1.08)) (twoWingChain C n).diskUnion
        (lowerLeftSupport C hn) :=
  ⟨mirrorPoint_mem_diskUnion C (lowerRight_support C hn).1,
    isMaxOn_normalValue_mirror C (lowerRight_support C hn).2⟩

theorem lowerRightSupport_x_pos : 0 < x (lowerRightSupport C hn) := by
  refine (rightRail_x_pos_or_start C (lowerRightSupport_mem_rightRail C hn)).resolve_right ?_
  have h := lower_normalValue_start_lt C (lowerRight_support C hn).2
  rw [← normalValue_rootStart R lower] at h
  exact ne_of_apply_ne _ h.ne'

theorem lowerLeftSupport_x_neg : x (lowerLeftSupport C hn) < 0 :=
  neg_lt_zero.mpr (lowerRightSupport_x_pos C hn)

theorem supports_nodup :
    [rootTop R, upperRightSupport R, lowerRightSupport C hn,
      lowerLeftSupport C hn, upperLeftSupport R].Nodup := by
  have hu := upperRightSupport_x_pos R
  have hl := lowerRightSupport_x_pos C hn
  have hu' := upperLeftSupport_x_neg R
  have hl' := lowerLeftSupport_x_neg C hn
  have hr : upperRightSupport R ≠ lowerRightSupport C hn :=
    ne_of_apply_ne (normalValue R lower 1.08)
      ((lower_normalValue_lt_start_of_upper C hn (Or.inl (upperRightSupport_mem_rootHalf R))).trans
        (lower_normalValue_start_lt C (lowerRight_support C hn).2)).ne
  have hm : lowerLeftSupport C hn ≠ upperLeftSupport R :=
    mirrorPoint_involutive.injective.ne hr.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨ne_of_apply_ne x hu.ne, ne_of_apply_ne x hl.ne, ne_of_apply_ne x hl'.ne',
      ne_of_apply_ne x hu'.ne'⟩,
    ⟨hr, ne_of_apply_ne x (hl'.trans hu).ne', ne_of_apply_ne x (hu'.trans hu).ne'⟩,
    ⟨ne_of_apply_ne x (hl'.trans hl).ne', ne_of_apply_ne x (hu'.trans hl).ne'⟩, hm⟩

end TwoWingChain

end DelaunayStretch.LowerBound
