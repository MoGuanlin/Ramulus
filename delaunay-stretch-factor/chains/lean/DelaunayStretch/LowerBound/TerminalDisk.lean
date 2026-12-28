module

public import DelaunayStretch.LowerBound.SwitchDisk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

variable (R : ODERootData)

section Data

variable (n : ℕ)

def wingTerminalControl : ℝ := R.frozenTerminalControl n (frozenWing R n).Y

def terminalRadius : ℝ := R.cycleWidth n / wingTerminalControl R n

theorem terminalRadius_control :
    (restartGate R (Fin.last n)).h / terminalRadius R n = wingTerminalControl R n := by
  rw [restartGate_h, Fin.val_last, terminalRadius, div_div_cancel₀ (R.cycleWidth_pos n).ne']

def rightTerminal : Pt :=
  let r := terminalRadius R n
  let O := (restartGate R (Fin.last n)).center r
  let φ := R.q + wingTerminalControl R n
  !₂[x O + r * cos φ, y O + (-1) ^ n * r * sin φ]

def terminalRailArc (s : Side) : RailArc :=
  if sideSign s = (-1) ^ n then R.terminalShortArc (wingTerminalControl R n)
  else R.terminalLongArc (wingTerminalControl R n)

theorem terminalRailArc_sides :
    terminalRailArc R n (shortSide n) = R.terminalShortArc (wingTerminalControl R n) ∧
    terminalRailArc R n (shortSide (n + 1)) = R.terminalLongArc (wingTerminalControl R n) := by
  simp only [terminalRailArc, sideSign_eq_iff, ite_true, ite_eq_right (shortSide_succ_ne n),
    and_self]

theorem terminalRailArc_start (s : Side) :
    let G := restartGate R (Fin.last n)
    railAngle s G.angle (G.h / terminalRadius R n) = (terminalRailArc R n s).start := by
  dsimp only
  rw [terminalRadius_control]
  change railAngle s ((-1) ^ n * R.q) _ = _
  rw [railAngle_signed (abs_neg_one_pow n), terminalRailArc]
  split
  · exact (R.terminal_endpoints _).1.symm
  · exact (R.terminal_endpoints _).2.1.symm

theorem terminalRailArc_finish (s : Side) :
    (terminalRailArc R n s).finish = sideSign s * ((-1) ^ n * (R.q + wingTerminalControl R n)) := by
  have he : |(-1 : ℝ) ^ n| = 1 := abs_neg_one_pow _
  rcases eq_or_eq_neg_of_abs_eq he with h | h <;> cases s <;>
    norm_num [terminalRailArc, sideSign, h, (R.terminal_endpoints _).2.2,
      ODERootData.terminalShortArc]

end Data

variable {R} (C : LowerNumericCertificate R) (n : ℕ)
include C

theorem wingTerminalControl_mem : wingTerminalControl R n ∈ terminalControls :=
  Ioo_subset_Icc_self (wing_terminal_control C n).1

theorem wingTerminalControl_coarse : wingTerminalControl R n ∈ coarseTerminalControls :=
  Ioo_subset_Icc_self (terminalControls_subset_coarse (wingTerminalControl_mem C n))

theorem terminalGate_width :
    (restartGate R (Fin.last n)).h ∈ Ioo 0 (terminalRadius R n) := by
  have ha := coarseTerminalControls_subset (wingTerminalControl_coarse C n)
  rw [restartGate_h, Fin.val_last, terminalRadius, mem_Ioo, lt_div_iff₀ ha.1]
  exact ⟨R.cycleWidth_pos n, mul_lt_of_lt_one_right (R.cycleWidth_pos n) ha.2⟩

theorem terminalRadius_pos : 0 < terminalRadius R n :=
  (terminalGate_width C n).1.trans (terminalGate_width C n).2

def terminalDisk : Disk :=
  (restartGate R (Fin.last n)).disk (terminalRadius R n) (terminalRadius_pos C n)

theorem terminal_lt_switch (j : ℕ) {a : ℝ} (ha : a ∈ coarseTerminalControls) :
    R.cycleWidth (j + 1) / a < switchRadius R j := by
  have ht : R.t < a := by linarith only [C.terminal_parent_controls.2, ha.1]
  apply (div_lt_div_of_pos_left (R.cycleWidth_pos (j + 1)) R.t_mem.1 ht).trans_eq
  rw [switch_output_eq, mul_div_cancel_right₀ _ R.t_mem.1.ne']

theorem terminal_lt_prefix {i : ℕ} (hi : i < (prefixMesh R 0).count)
    {a : ℝ} (ha : a ∈ coarseTerminalControls) :
    R.cycleWidth 0 / a < (prefixMesh R 0).radius i := by
  have hs : R.sigma R.q < a := by linarith only [C.terminal_parent_controls.1, ha.1]
  refine (div_lt_div_of_pos_left (R.cycleWidth_pos 0) (R.ode R.q R.q_mem).1.1 hs).trans ?_
  rw [R.cycleWidth_zero]
  exact ((prefixMesh R 0).radius_bounds C hi).1

def terminalParent : ℕ → Disk
  | 0 => cellDisk C (n := 0) 0 (Nat.sub_one_lt (prefixMesh R 0).count_pos.ne')
  | j + 1 => switchDisk R (Fin.last j)

theorem terminalDisk_pencil :
    (restartGate R (Fin.last n)).Pencil (terminalParent C n) (terminalDisk C n) := by
  have hc := restartGate_crossesAxis C (Fin.last n)
  have hw := (terminalGate_width C n).2
  have ha := wingTerminalControl_coarse C n
  cases n with
  | zero =>
    have hp := (meshes R 0 0).count_pos
    have hg : nodeGate R (n := 0) 0 (meshes R 0 0).count = restartGate R (Fin.last 0) :=
      prefix_end_gate R 0
    rw [terminalParent, cellDisk_eq_exit, Nat.sub_add_cancel hp, hg]
    exact hc.pencil hw (terminal_lt_prefix C (Nat.sub_one_lt hp.ne') ha)
  | succ j =>
    rw [terminalParent, switchDisk_eq_exit, Fin.succ_last]
    exact hc.pencil hw (terminal_lt_switch C j ha)

theorem rightTerminal_eq : rightTerminal R n = !₂[terminalX R n, 0] := by
  let G := restartGate R (Fin.last n)
  let r := terminalRadius R n
  let a := wingTerminalControl R n
  have hoff : G.offset r = r * d a := by
    rw [G.offset_eq_mul_d (terminalRadius_pos C n), terminalRadius_control]
  have he : |(-1 : ℝ) ^ n| = 1 := abs_neg_one_pow _
  apply pt_ext
  · change R.D * sin R.D + (frozenWing R n).X - G.offset r * cos ((-1) ^ n * R.q) +
      r * cos (R.q + a) = terminalX R n
    rw [hoff, cos_signed he]
    exact (terminal_endpoint_x _ _ (Ioo_subset_Icc_self (wing_terminal_box C n).1)
      (wingTerminalControl_coarse C n) (wing_terminal_control C n).2.1).1
  · change (frozenWing R n).Y - R.y₀ - G.offset r * sin ((-1) ^ n * R.q) +
      (-1) ^ n * r * sin (R.q + a) = 0
    rw [hoff, sin_signed he]
    have hy : (frozenWing R n).Y + (-1) ^ n * r * (sin (R.q + a) - d a * sin R.q) =
        R.y₀ := wing_terminal_query C n
    linear_combination hy

theorem rightTerminal_axis : y (rightTerminal R n) = 0 := by
  rw [rightTerminal_eq C n]
  rfl

theorem rightTerminal_progress :
    let G := restartGate R (Fin.last n)
    x (rightTerminal R n) - x G.contact ∈ Ioo 0 G.h := by
  dsimp only
  rw [rightTerminal_eq C n, restartGate_h, restartGate, planarGate_contact]
  exact terminal_progress C n

theorem terminalDisk_arcPoint (s : Side) :
    (terminalDisk C n).arcPoint s (π / 2 - (terminalRailArc R n s).finish) =
      rightTerminal R n := by
  rw [terminalRailArc_finish]
  have he : |(-1 : ℝ) ^ n| = 1 := abs_neg_one_pow _
  cases s <;> apply pt_ext <;>
    simp [Disk.arcPoint, terminalDisk, PlanarGate.disk, rightTerminal, sideSign, x, y,
      -sub_neg_eq_add, sin_pi_div_two_sub, cos_pi_div_two_sub, cos_signed he, sin_signed he] <;>
    ring

theorem rightTerminal_on : rightTerminal R n ∈ (terminalDisk C n).circle := by
  rw [← terminalDisk_arcPoint C n upper]
  exact Disk.arcPoint_mem_circle ..

theorem rightTerminal_forward : x (terminalDisk C n).center < x (rightTerminal R n) := by
  have ha : R.q + wingTerminalControl R n ∈ Ioo (0.313 : ℝ) 0.314 :=
    (R.terminal_short_angles (wingTerminalControl_mem C n)).2
  exact lt_add_of_pos_right _ (mul_pos (terminalRadius_pos C n)
    (cos_pos_of_mem_Ioo (x := R.q + wingTerminalControl R n)
      (by constructor <;> linarith only [ha.1, ha.2, pi_gt_three])))

theorem terminalRailArc_positions (s : Side) :
    let A := terminalRailArc R n s
    π / 2 - A.start ∈ Ioc (-π) π ∧ π / 2 - A.finish ∈ Ioc (-π) π := by
  have ha := wingTerminalControl_mem C n
  dsimp only [terminalRailArc]
  split
  · obtain ⟨hs, hf⟩ := R.terminal_short_angles ha
    constructor <;> constructor <;> linarith only [hs.1, hs.2, hf.1, hf.2, pi_gt_three]
  · obtain ⟨hs, hf⟩ := R.terminal_long_angles ha
    constructor <;> constructor <;> linarith only [hs.1, hs.2, hf.1, hf.2, pi_gt_three]

theorem terminalDisk_arcPos (s : Side) :
    let O := terminalDisk C n
    let A := terminalRailArc R n s
    O.arcPos s ((restartGate R (Fin.last n)).endpoint s) = π / 2 - A.start ∧
      O.arcPos s (rightTerminal R n) = π / 2 - A.finish := by
  obtain ⟨hl, hu⟩ := terminalRailArc_positions C n s
  constructor
  · rw [← terminalRailArc_start] at hl ⊢
    obtain ⟨hh, hr⟩ := terminalGate_width C n
    exact PlanarGate.arcPos_endpoint _ hh hr s hl
  · rw [← terminalDisk_arcPoint C n s, Disk.arcPos_arcPoint _ _ hu]

theorem terminalDisk_ordered (s : Side) :
    let O := terminalDisk C n
    O.arcPos s ((restartGate R (Fin.last n)).endpoint s) < O.arcPos s (rightTerminal R n) := by
  intro O
  rw [O.arcPos_right s (rightTerminal_on C n) (rightTerminal_axis C n) (rightTerminal_forward C n)]
  exact ((terminalDisk_pencil C n).chords.2.endpoint_arcPos_mem s).2

theorem terminalDisk_rail_x (s : Side) :
    let p := (restartGate R (Fin.last n)).endpoint s
    x (rightTerminal R n) - x p = terminalRadius R n * (terminalRailArc R n s).xAdvance ∧
      x p < x (rightTerminal R n) := by
  intro p
  have ha := wingTerminalControl_mem C n
  have hpos : 0 < (terminalRailArc R n s).xAdvance := by
    rw [terminalRailArc]
    split
    · exact (R.terminal_short_arc_bounds ha).2
    · exact (R.terminal_long_arc_bounds ha).2
  have hp : p ∈ (terminalDisk C n).circle := (terminalDisk_pencil C n).chords.2.on_circle s
  obtain ⟨hs, hf⟩ := terminalDisk_arcPos C n s
  have hx : x (rightTerminal R n) - x p =
      terminalRadius R n * (terminalRailArc R n s).xAdvance := by
    rw [← Disk.arcPoint_arcPos _ s (rightTerminal_on C n), ← Disk.arcPoint_arcPos _ s hp,
      hf, hs, Disk.x_arcPoint, Disk.x_arcPoint, sin_pi_div_two_sub, sin_pi_div_two_sub,
      add_sub_add_left_eq_sub, ← mul_sub]
    rfl
  exact ⟨hx, sub_pos.mp ((mul_pos (terminalRadius_pos C n) hpos).trans_eq hx.symm)⟩

theorem terminalDisk_rail_on_side (s : Side) :
    let O := terminalDisk C n
    let A := terminalRailArc R n s
    {p ∈ O.circle | 0 ≤ s.height p ∧ 0 ≤ (restartGate R (Fin.last n)).normalCoord p} =
      (fun a => O.arcPoint s (π / 2 - a)) '' Icc A.finish A.start := by
  intro O A
  have H := (terminalDisk_pencil C n).chords.2
  obtain ⟨hs, hf⟩ := terminalDisk_arcPos C n s
  have he : π / 2 - A.finish = O.arcHalfAngle s := hf.symm.trans
    (O.arcPos_right s (rightTerminal_on C n) (rightTerminal_axis C n) (rightTerminal_forward C n))
  ext p
  constructor
  · rintro ⟨hp, hy, hg⟩
    have hl := (H.normalCoord_nonneg_iff s hp hy).mp hg
    have hu := ((O.arcPos_mem_iff s H.center_height hp).mpr hy).2
    refine ⟨π / 2 - O.arcPos s p, ⟨le_sub_comm.mpr (hu.trans_eq he.symm),
      sub_le_comm.mpr (hs.ge.trans hl)⟩, ?_⟩
    simp only [sub_sub_cancel, O.arcPoint_arcPos s hp]
  · rintro ⟨a, ⟨hl, hu⟩, rfl⟩
    have h := hs.trans_le (sub_le_sub_left hu _)
    obtain ⟨hy, ht⟩ := H.arcPoint_spec s
      ⟨(H.endpoint_arcPos_mem s).1.le.trans h, (sub_le_sub_left hl _).trans_eq he⟩
    have hp := O.arcPoint_mem_circle s (π / 2 - a)
    exact ⟨hp, hy, (H.normalCoord_nonneg_iff s hp hy).mpr (h.trans_eq ht.symm)⟩

theorem terminalDisk_remaining_rails :
    let O := terminalDisk C n
    let incoming := O.circle ∩ (terminalParent C n).closedDisk
    O.circle \ capInterior O incoming =
      ⋃ s, (fun a => O.arcPoint s (π / 2 - a)) ''
        Icc (terminalRailArc R n s).finish (terminalRailArc R n s).start := by
  have H := terminalDisk_pencil C n
  dsimp only
  rw [H.incoming_cap, H.chords.2.back_interior]
  simp_rw [← terminalDisk_rail_on_side C n]
  ext p
  rw [mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨s, hs⟩ := exists_side_height_nonneg p
    exact ⟨s, hp, hs, le_of_not_gt fun h => hn ⟨hp, h⟩⟩
  · rintro ⟨s, hp, _, hg⟩
    exact ⟨hp, fun h => hg.not_gt h.2⟩

def terminalRail (s : Side) : ℝ :=
  let O := terminalDisk C n
  O.radius * (O.arcPos s (rightTerminal R n) - O.arcPos s ((restartGate R (Fin.last n)).endpoint s))

theorem terminalDisk_rail_span (s : Side) :
    terminalRail C n s = terminalRadius R n * (terminalRailArc R n s).span := by
  obtain ⟨hs, hf⟩ := terminalDisk_arcPos C n s
  simp only [terminalRail, hs, hf, sub_sub_sub_cancel_left]
  rfl

theorem terminalDisk_rail (s : Side) :
    let a := wingTerminalControl R n
    let r := terminalRadius R n
    terminalRail C n s =
      if sideSign s = (-1) ^ n then r * (arcsin a - a) else r * (arcsin a + a) := by
  rw [terminalDisk_rail_span, terminalRailArc]
  split
  · rw [R.terminal_short_span]
  · rw [R.terminal_long_span]

theorem terminalDisk_rail_pos (s : Side) : 0 < terminalRail C n s :=
  mul_pos (terminalRadius_pos C n) (sub_pos.mpr (terminalDisk_ordered C n s))

theorem terminalDisk_rail_balance :
    let w := terminalRail C n
    (w upper + w lower) / 2 = R.cycleWidth n * terminalA (wingTerminalControl R n) ∧
      w upper - w lower = -2 * ((-1) ^ n * (restartGate R (Fin.last n)).h) := by
  have hm := R.terminal_mean_eq (R.cycleWidth n) (wingTerminalControl R n)
  rw [R.terminal_short_span, R.terminal_long_span] at hm
  have hd := (terminal_rail_lengths (R.cycleWidth_pos n) (wingTerminalControl_coarse C n)).2.2
  have he : |(-1 : ℝ) ^ n| = 1 := abs_neg_one_pow _
  simp only [terminalDisk_rail, terminalRadius, sideSign, restartGate_h, Fin.val_last]
  rcases eq_or_eq_neg_of_abs_eq he with h | h
  · norm_num [h]
    exact ⟨hm, hd.trans (neg_mul _ _)⟩
  · norm_num [h]
    exact ⟨(congrArg (· / 2) (add_comm _ _)).trans hm, by linarith only [hd]⟩

theorem terminalDisk_mean_lt :
    (terminalRail C n upper + terminalRail C n lower) / 2 < 2 * R.cycleWidth n := by
  rw [(terminalDisk_rail_balance C n).1]
  exact (terminal_cap_bounds (R.cycleWidth_pos n) (Ioo_subset_Icc_self (wing_terminal_box C n).1)
    (wingTerminalControl_coarse C n)).1.2

end DelaunayStretch.LowerBound
