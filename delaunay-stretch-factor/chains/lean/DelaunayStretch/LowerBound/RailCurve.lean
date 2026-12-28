module

public import DelaunayStretch.LowerBound.RailWingBounds
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side

def rootTop (R : ODERootData) : Pt := !₂[0, 1 - R.y₀]

def rootStart (R : ODERootData) (s : Side) : Pt := (rootDisk R).arcPoint s 0

def rootHalf (R : ODERootData) (s : Side) : Set Pt :=
  (rootDisk R).arcPoint s '' Icc 0 (rootPos R s)

theorem rootStart_upper (R : ODERootData) : rootStart R upper = rootTop R := by
  apply pt_ext <;> simp [rootStart, Disk.arcPoint, rootDisk, rootTop, x, y, sub_eq_neg_add]

theorem rootStart_lower (R : ODERootData) : rootStart R lower = rootW R :=
  (rootDisk_right_arcPoint R lower).trans (rootRightGate_lower R)

theorem rootStart_x (R : ODERootData) (s : Side) : x (rootStart R s) = 0 := by
  simp [rootStart, Disk.arcPoint, rootDisk, x]

theorem mirror_rootStart (R : ODERootData) (s : Side) :
    mirrorPoint (rootStart R s) = rootStart R s := by
  apply pt_ext <;> simp [rootStart_x]

theorem rootStart_injective (R : ODERootData) : Function.Injective (rootStart R) := by
  have h : rootTop R ≠ rootW R := by
    intro he
    have hy : 1 - R.y₀ = -1 - R.y₀ := congrArg y he
    linarith only [hy]
  intro s t
  cases s <;> cases t <;> simp [rootStart_upper, rootStart_lower, h, h.symm]

theorem rootHalf_upper (R : ODERootData) : rootHalf R upper = rootRightArc R := rfl

theorem rootHalf_lower (R : ODERootData) : rootHalf R lower = {rootW R} := by
  rw [rootHalf, rootPos, Icc_self, image_singleton, ← rootStart_lower]
  rfl

theorem rootDisk_halves (R : ODERootData) (s : Side) :
    gateArc (rootDisk R) (rootLeftGate R) (rootRightGate R) s =
      mirrorPoint '' rootHalf R s ∪ rootHalf R s := by
  cases s with
  | upper =>
    rw [rootHalf_upper, rootRightArc_eq]
    exact rootDisk_upper_halves R
  | lower =>
    have he := (rootDisk_endpoint_eq_iff R lower).mpr rfl
    rw [(rootDisk_chords R).1.gateArc_singleton lower he, rootLeftGate_lower,
      rootHalf_lower, ← rootStart_lower, image_singleton, mirror_rootStart, union_self]

theorem rootPos_nonneg (R : ODERootData) (s : Side) : 0 ≤ rootPos R s := by
  cases s
  · exact (mul_pos two_pos R.D_mem.1).le
  · exact le_rfl

theorem rootStart_mem_rootHalf (R : ODERootData) (s : Side) :
    rootStart R s ∈ rootHalf R s :=
  mem_image_of_mem _ (left_mem_Icc.mpr (rootPos_nonneg R s))

theorem root_endpoint_mem_rootHalf (R : ODERootData) (s : Side) :
    (rootRightGate R).endpoint s ∈ rootHalf R s :=
  ⟨_, right_mem_Icc.mpr (rootPos_nonneg R s), rootDisk_right_arcPoint R s⟩

theorem rootHalf_order (R : ODERootData) (s : Side) :
    HeightDecreasesOn (rootDisk R) s (rootHalf R s) ∧
      XIncreasesOn (rootDisk R) s (rootHalf R s) := by
  cases s
  · exact rootRightArc_order R
  · simp [rootHalf_lower, HeightDecreasesOn, XIncreasesOn]

variable {R : ODERootData} {s : Side} {p : Pt}

theorem mem_rootHalf_iff :
    p ∈ rootHalf R s ↔ p ∈ (rootDisk R).circle ∧
      (rootDisk R).arcPos s p ∈ Icc 0 (rootPos R s) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hπ : rootPos R s ≤ π := by
      rw [← (rootDisk_arcPos R s).2]
      exact Complex.arg_le_pi _
    have ha' : a ∈ Ioc (-π) π := ⟨(neg_lt_zero.mpr pi_pos).trans_le ha.1, ha.2.trans hπ⟩
    exact ⟨Disk.arcPoint_mem_circle _ _ _, by rwa [Disk.arcPos_arcPoint _ _ ha']⟩
  · rintro ⟨hp, ha⟩
    exact ⟨_, ha, (rootDisk R).arcPoint_arcPos s hp⟩

theorem rootHalf_x_pos_or_start (hp : p ∈ rootHalf R s) : 0 < x p ∨ p = rootStart R s := by
  obtain ⟨hc, hl, _⟩ := mem_rootHalf_iff.mp hp
  rcases hl.eq_or_lt with he | hl
  · right
    rw [rootStart, he, Disk.arcPoint_arcPos _ s hc]
  have h := (rootHalf_order R s).2 (rootStart_mem_rootHalf R s) hp
  rw [rootStart_x, rootStart, Disk.arcPos_arcPoint _ _ ⟨neg_lt_zero.mpr pi_pos, pi_pos.le⟩] at h
  exact Or.inl (h hl)

theorem rootHalf_exit_bounds (hp : p ∈ rootHalf R s) :
    x p ≤ x ((rootRightGate R).endpoint s) ∧
      s.height ((rootRightGate R).endpoint s) ≤ s.height p := by
  obtain ⟨hc, _, hu⟩ := mem_rootHalf_iff.mp hp
  rw [← (rootDisk_arcPos R s).2] at hu
  rcases hu.eq_or_lt with he | hu
  · rw [(rootDisk R).arcPos_injOn s hc ((rootDisk_chords R).2.on_circle s) he]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hh, hx⟩ := rootHalf_order R s
  have hq := root_endpoint_mem_rootHalf R s
  exact ⟨(hx hp hq hu).le, (hh hp hq hu).le⟩

theorem rootHalf_height_pos (hp : p ∈ rootHalf R s) : 0 < s.height p :=
  ((rootRightGate_crossesAxis R).height_endpoint s).trans_le (rootHalf_exit_bounds hp).2

variable {n : ℕ} (C : LowerNumericCertificate R)

def rightRail (n : ℕ) (s : Side) : Set Pt :=
  rootHalf R s ∪ ⋃ i, CappedWing.arc C n i s

theorem rootHalf_inter_arc_iff {i : Fin (wingCount R n)} :
    p ∈ rootHalf R s ∩ CappedWing.arc C n i s ↔
      i = 0 ∧ p = (rootRightGate R).endpoint s := by
  constructor
  · rintro ⟨hr, hp⟩
    have hx := CappedWing.rightOfEntry_of_le C (Fin.zero_le i) s
    rw [Fin.castSucc_zero, CappedWing.pos_zero] at hx
    have he : p = (rootRightGate R).endpoint s := by
      by_contra h
      exact (rootHalf_exit_bounds hr).1.not_gt (hx hp h)
    subst p
    exact ⟨(CappedWing.root_endpoint_mem_arc_iff C i s).mp hp, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨root_endpoint_mem_rootHalf R s, (CappedWing.root_endpoint_mem_arc_iff C 0 s).mpr rfl⟩

theorem rootStart_mem_rightRail (n : ℕ) (s : Side) : rootStart R s ∈ rightRail C n s :=
  Or.inl (rootStart_mem_rootHalf R s)

theorem rightTerminal_mem_rightRail (n : ℕ) (s : Side) : rightTerminal R n ∈ rightRail C n s :=
  Or.inr (mem_iUnion.mpr ⟨_, CappedWing.terminal_mem_arc C n s⟩)

theorem rightRail_x_pos_or_start (hp : p ∈ rightRail C n s) : 0 < x p ∨ p = rootStart R s := by
  rcases hp with hr | hw
  · exact rootHalf_x_pos_or_start hr
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  rcases CappedWing.arc_x_pos_or_root C hi with hx | ⟨_, rfl, rfl⟩
  · exact Or.inl hx
  · exact Or.inr (rootStart_lower R).symm

theorem rightRail_x_nonneg (hp : p ∈ rightRail C n s) : 0 ≤ x p := by
  rcases rightRail_x_pos_or_start C hp with hx | rfl
  · exact hx.le
  · exact (rootStart_x R s).ge

theorem rightRail_inter_mirror (n : ℕ) (s t : Side) :
    rightRail C n s ∩ mirrorPoint '' rightRail C n t =
      if s = t then {rootStart R s} else ∅ := by
  ext p
  have h : p ∈ rightRail C n s ∩ mirrorPoint '' rightRail C n t ↔
      s = t ∧ p = rootStart R s := by
    constructor
    · rintro ⟨hp, q, hq, rfl⟩
      have hx : x q ≤ 0 := neg_nonneg.mp (rightRail_x_nonneg C hp)
      have he := (rightRail_x_pos_or_start C hq).resolve_left hx.not_gt
      subst q
      rw [mirror_rootStart] at hp ⊢
      have hs := (rightRail_x_pos_or_start C hp).resolve_left (rootStart_x R t).not_gt
      exact ⟨rootStart_injective R hs.symm, hs⟩
    · rintro ⟨rfl, rfl⟩
      have hp := rootStart_mem_rightRail C n s
      exact ⟨hp, _, hp, mirror_rootStart R s⟩
  rw [h]
  by_cases he : s = t <;> simp [he]

theorem rightRail_height_nonneg (hn : 0 < n) (hp : p ∈ rightRail C n s) : 0 ≤ s.height p := by
  rcases hp with hr | hw
  · exact (rootHalf_height_pos hr).le
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  exact CappedWing.arc_height_nonneg C hn hi

theorem rightRail_axis_iff (hn : 0 < n) (hp : p ∈ rightRail C n s) :
    y p = 0 ↔ p = rightTerminal R n := by
  refine ⟨fun hy => ?_, fun he => he.symm ▸ rightTerminal_axis C n⟩
  rcases hp with hr | hw
  · exact ((rootHalf_height_pos hr).ne' ((s.height_eq_zero_iff p).mpr hy)).elim
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  exact ((CappedWing.arc_axis_iff C hn hi).mp hy).2

theorem rightRail_inter (hn : 0 < n) :
    rightRail C n upper ∩ rightRail C n lower = {rightTerminal R n} := by
  rw [← CappedWing.sides_inter C hn]
  refine Subset.antisymm ?_ (inter_subset_inter subset_union_right subset_union_right)
  rintro p ⟨hu, hl⟩
  have hyu : 0 ≤ y p := rightRail_height_nonneg C hn hu
  have hyl : y p ≤ 0 := neg_nonneg.mp (rightRail_height_nonneg C hn hl)
  exact ⟨Or.resolve_left hu fun h => hyl.not_gt (rootHalf_height_pos h),
    Or.resolve_left hl fun h => hyu.not_gt (neg_pos.mp (rootHalf_height_pos h))⟩

theorem rightRail_coordinate_bounds (hn : 0 < n) (hp : p ∈ rightRail C n s) :
    x p ∈ Ico (0 : ℝ) 1.25 ∧ y p + R.y₀ ∈ Ioc (-2 : ℝ) 1 := by
  rcases hp with hr | hw
  · have hd : dist p (rootDisk R).center = 1 := (mem_rootHalf_iff.mp hr).1
    have hx := (abs_le.mp ((abs_x_sub_le_dist _ _).trans hd.le)).2
    have hy := (abs_y_sub_le_dist _ _).trans hd.le
    change x p - 0 ≤ 1 at hx
    change |y p - -R.y₀| ≤ 1 at hy
    rw [sub_neg_eq_add, abs_le] at hy
    exact ⟨⟨rightRail_x_nonneg C (n := n) (Or.inl hr), by linarith only [hx]⟩,
      by linarith only [hy.1], hy.2⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  exact CappedWing.arc_coordinate_bounds C hn hi

def fullRail (n : ℕ) (s : Side) : Set Pt :=
  mirrorPoint '' rightRail C n s ∪ rightRail C n s

def railCurve (n : ℕ) : Set Pt := fullRail C n upper ∪ fullRail C n lower

theorem fullRail_eq (n : ℕ) (s : Side) :
    fullRail C n s = gateArc (rootDisk R) (rootLeftGate R) (rootRightGate R) s ∪
      (mirrorPoint '' (⋃ i, CappedWing.arc C n i s) ∪ ⋃ i, CappedWing.arc C n i s) := by
  rw [fullRail, rightRail, image_union, union_union_union_comm, rootDisk_halves]

theorem mirrorPoint_fullRail (n : ℕ) (s : Side) :
    mirrorPoint '' fullRail C n s = fullRail C n s := by
  rw [fullRail, image_union, mirrorPoint_involutive.leftInverse.image_image, union_comm]

theorem mirrorPoint_railCurve (n : ℕ) : mirrorPoint '' railCurve C n = railCurve C n := by
  rw [railCurve, image_union, mirrorPoint_fullRail, mirrorPoint_fullRail]

theorem fullRail_inter (hn : 0 < n) :
    fullRail C n upper ∩ fullRail C n lower = {leftTerminal R n, rightTerminal R n} := by
  rw [fullRail, fullRail, union_inter_distrib_right, inter_union_distrib_left,
    inter_union_distrib_left, ← image_inter mirrorPoint_involutive.injective,
    rightRail_inter C hn, image_singleton, inter_comm (mirrorPoint '' _) (rightRail C n lower),
    rightRail_inter_mirror, rightRail_inter_mirror, ite_eq_right (by decide : lower ≠ upper),
    ite_eq_right (by decide : upper ≠ lower), union_empty, empty_union, singleton_union]
  rfl

theorem fullRail_coordinate_bounds (hn : 0 < n) (hp : p ∈ fullRail C n s) :
    |x p| < 1.25 ∧ y p + R.y₀ ∈ Ioc (-2 : ℝ) 1 := by
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · obtain ⟨hx, hy⟩ := rightRail_coordinate_bounds C hn hq
    rw [x_mirrorPoint, abs_neg, abs_of_nonneg hx.1, y_mirrorPoint]
    exact ⟨hx.2, hy⟩
  obtain ⟨hx, hy⟩ := rightRail_coordinate_bounds C hn hp
  rw [abs_of_nonneg hx.1]
  exact ⟨hx.2, hy⟩

theorem railCurve_coordinate_bounds (hn : 0 < n) (hp : p ∈ railCurve C n) :
    |x p| < 1.25 ∧ y p + R.y₀ ∈ Ioc (-2 : ℝ) 1 := by
  rcases hp with hp | hp <;> exact fullRail_coordinate_bounds C hn hp

theorem isCompact_rightRail (n : ℕ) (s : Side) : IsCompact (rightRail C n s) := by
  refine (isCompact_Icc.image ((rootDisk R).continuous_arcPoint s)).union (isCompact_iUnion ?_)
  exact fun i => isCompact_Icc.image ((CappedWing.disk C n i).continuous_arcPoint s)

theorem isCompact_fullRail (n : ℕ) (s : Side) : IsCompact (fullRail C n s) := by
  have hr := isCompact_rightRail C n s
  exact (hr.image mirrorPoint_isometry.continuous).union hr

theorem isCompact_railCurve (n : ℕ) : IsCompact (railCurve C n) :=
  (isCompact_fullRail C n upper).union (isCompact_fullRail C n lower)

theorem isPathConnected_rightRail (n : ℕ) (s : Side) : IsPathConnected (rightRail C n s) := by
  have hr : IsPathConnected (rootHalf R s) :=
    ((convex_Icc _ _).isPathConnected (nonempty_Icc.mpr (rootPos_nonneg R s))).image
      ((rootDisk R).continuous_arcPoint s)
  have start (p : Pt) (hp : p ∈ rootHalf R s) :
      JoinedIn (rightRail C n s) (rootStart R s) p :=
    (hr.joinedIn _ (rootStart_mem_rootHalf R s) _ hp).mono subset_union_left
  have step (i : Fin (wingCount R n)) (p : Pt) (hp : p ∈ CappedWing.arc C n i s) :
      JoinedIn (rightRail C n s) (CappedWing.pos C n i.castSucc s) p := by
    have ha : IsPathConnected (CappedWing.arc C n i s) :=
      ((convex_Icc _ _).isPathConnected (nonempty_Icc.mpr (CappedWing.ordered C n i s))).image
        ((CappedWing.disk C n i).continuous_arcPoint s)
    exact (ha.joinedIn _ (CappedWing.entrance_mem_arc C i s) _ hp).mono
      fun _ h => Or.inr (mem_iUnion.mpr ⟨i, h⟩)
  have level (j : Fin (wingCount R n + 1)) :
      JoinedIn (rightRail C n s) (rootStart R s) (CappedWing.pos C n j s) := by
    induction j using Fin.induction with
    | zero =>
      rw [CappedWing.pos_zero]
      exact start _ (root_endpoint_mem_rootHalf R s)
    | succ i ih => exact ih.trans (step i _ (CappedWing.exit_mem_arc C i s))
  refine ⟨_, rootStart_mem_rightRail C n s, ?_⟩
  rintro p (hp | hp)
  · exact start p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact (level i.castSucc).trans (step i p hi)

theorem isPathConnected_fullRail (n : ℕ) (s : Side) : IsPathConnected (fullRail C n s) := by
  have hr := isPathConnected_rightRail C n s
  have hp := rootStart_mem_rightRail C n s
  exact (hr.image mirrorPoint_isometry.continuous).union hr
    ⟨_, ⟨_, hp, mirror_rootStart R s⟩, hp⟩

end DelaunayStretch.LowerBound
