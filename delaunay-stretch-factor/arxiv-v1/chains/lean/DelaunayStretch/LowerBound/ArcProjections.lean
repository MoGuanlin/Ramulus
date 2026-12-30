module

public import DelaunayStretch.LowerBound.CentralChords
public import DelaunayStretch.NumericInterface.RailSwitchBounds
import DelaunayStretch.Transfer.ArcEdges
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Side Calibration Ladder
open scoped InnerProductSpace

theorem Disk.dist_eq_sin_half_arcPos (O : Disk) (s : Side) {p q : Pt}
    (hp : p ∈ O.circle) (hq : q ∈ O.circle) (ho : O.arcPos s p ≤ O.arcPos s q) :
    dist p q = 2 * O.radius * sin ((O.arcPos s q - O.arcPos s p) / 2) := by
  have hs := le_of_not_gt ((O.sin_half_arcPos_sub_neg_iff s q p).not.mpr ho.not_gt)
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_nonneg zero_le_two O.radius_pos.le) hs)).mp
  rw [dist_comm, ← O.norm_radial_sub s q p, Complex.norm_sub_sq_eq_norm_sub_norm_sq_add,
    O.norm_radial s p hp, O.norm_radial s q hq, sub_self]
  unfold arcPos
  ring

namespace LowerBound

def railProjection (s : Side) (B : ℝ) (p q : Pt) : ℝ :=
  ⟪q - p, railNormal s (B - π / 2)⟫_ℝ

theorem railProjection_eq (s : Side) (B : ℝ) (p q : Pt) :
    railProjection s B p q =
      (x q - x p) * sin B - sideSign s * (y q - y p) * cos B := by
  simp [railProjection, railNormal, PiLp.inner_apply, Fin.sum_univ_two, x, y,
    cos_sub_pi_div_two, sin_sub_pi_div_two]
  ring

theorem railProjection_add (s : Side) (B : ℝ) (p q r : Pt) :
    railProjection s B p q + railProjection s B q r = railProjection s B p r := by
  rw [railProjection, railProjection, ← inner_add_left, sub_add_sub_cancel']
  rfl

theorem railProjection_le_dist (s : Side) (B : ℝ) (p q : Pt) :
    railProjection s B p q ≤ dist p q := by
  exact (real_inner_le_norm _ _).trans_eq (by rw [norm_railNormal, mul_one, ← dist_eq_norm,
    dist_comm])

namespace TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {i : Fin (wingCount R n + wingCount R n + 1)} {s : Side} {p q : Pt} {B : ℝ}

def railExcess (n : ℕ) (s : Side) (B : ℝ) (p q : Pt) : ℝ :=
  railProjection s B p q - railK * (railLabel C n q - railLabel C n p)

theorem railExcess_add (n : ℕ) (s : Side) (B : ℝ) (p q r : Pt) :
    railExcess C n s B p q + railExcess C n s B q r = railExcess C n s B p r := by
  rw [railExcess, railExcess, sub_add_sub_comm, railProjection_add, ← mul_add,
    sub_add_sub_cancel']
  rfl

theorem chord_of_railExcess_nonneg (ho : railLabel C n p ≤ railLabel C n q)
    (he : 0 ≤ railExcess C n s B p q) :
    railK * |railLabel C n p - railLabel C n q| ≤ dist p q := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ho)]
  exact (sub_nonneg.mp he).trans (railProjection_le_dist s B p q)

def arcAngle (n : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) (p : Pt) : ℝ :=
  π / 2 - ((twoWingChain C n).disk i).arcPos s p

def subarcAngles (n : ℕ) (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) (p q : Pt) : RailArc :=
  ⟨arcAngle C n i s p, arcAngle C n i s q⟩

def markedAngles (n : ℕ) (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) : RailArc :=
  let Q := twoWingChain C n
  subarcAngles C n i s (Q.pos (tag i.castSucc s)) (Q.pos (tag i.succ s))

theorem arcAngle_mem (hp : p ∈ arc C n i s) :
    arcAngle C n i s p ∈ Icc (markedAngles C n i s).finish (markedAngles C n i s).start := by
  obtain ⟨_, hl, hu⟩ := (mem_arc_iff C).mp hp
  exact ⟨sub_le_sub_left hu _, sub_le_sub_left hl _⟩

theorem railLabel_le_iff_arcAngle_le (hn : 0 < n) (hp : p ∈ arc C n i s)
    (hq : q ∈ arc C n i s) :
    railLabel C n p ≤ railLabel C n q ↔ arcAngle C n i s q ≤ arcAngle C n i s p := by
  rw [railLabel_le_iff_arcPos_le C hn hp hq, arcAngle, arcAngle, sub_le_sub_iff_left]

theorem railLabel_sub_eq_span (hn : 0 < n) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s) :
    railLabel C n q - railLabel C n p =
      ((twoWingChain C n).disk i).radius * (subarcAngles C n i s p q).span := by
  rw [railLabel_sub C hn hp hq, RailArc.span, subarcAngles, arcAngle, arcAngle,
    sub_sub_sub_cancel_left]

theorem railProjection_eq_projection (B : ℝ) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s) :
    railProjection s B p q =
      ((twoWingChain C n).disk i).radius * (subarcAngles C n i s p q).projection B := by
  let O := (twoWingChain C n).disk i
  have h (a : Pt) (ha : a ∈ arc C n i s) :
      normalValue R s (B - π / 2) a =
        normalValue R s (B - π / 2) O.center - O.radius * sin (arcAngle C n i s a - B) := by
    have he := normalValue_arcPoint O s R (B - π / 2) (O.arcPos s a)
    rw [O.arcPoint_arcPos s ((mem_arc_iff C).mp ha).1,
      show π / 2 - O.arcPos s a - (B - π / 2) = arcAngle C n i s a - B + π / 2 by
        unfold arcAngle O
        ring,
      cos_add_pi_div_two, mul_neg, ← sub_eq_add_neg] at he
    exact he
  rw [railProjection, ← normalValue_sub R, h q hq, h p hp, sub_sub_sub_cancel_left, ← mul_sub]
  rfl

variable (hn : 0 < n)
section Subarc
include hn

theorem railExcess_subarc (B : ℝ) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s) :
    railExcess C n s B p q =
      ((twoWingChain C n).disk i).radius * (subarcAngles C n i s p q).excess B := by
  rw [railExcess, railProjection_eq_projection C B hp hq, railLabel_sub_eq_span C hn hp hq,
    RailArc.excess, mul_sub, mul_left_comm railK]

theorem railExcess_arc (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) (B : ℝ) :
    let Q := twoWingChain C n
    railExcess C n s B (Q.pos (tag i.castSucc s)) (Q.pos (tag i.succ s)) =
      (Q.disk i).radius * (markedAngles C n i s).excess B :=
  railExcess_subarc C hn B (entrance_mem_arc C i s) (exit_mem_arc C i s)

theorem railExcess_prefix (B : ℝ) (hp : p ∈ arc C n i s) :
    let Q := twoWingChain C n
    railExcess C n s B (Q.pos (tag i.castSucc s)) p =
      (Q.disk i).radius * ((markedAngles C n i s).prefix (arcAngle C n i s p)).excess B :=
  railExcess_subarc C hn B (entrance_mem_arc C i s) hp

theorem railExcess_suffix (B : ℝ) (hp : p ∈ arc C n i s) :
    let Q := twoWingChain C n
    railExcess C n s B p (Q.pos (tag i.succ s)) =
      (Q.disk i).radius * ((markedAngles C n i s).suffix (arcAngle C n i s p)).excess B :=
  railExcess_subarc C hn B hp (exit_mem_arc C i s)

theorem railExcess_ge {m : ℝ} (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s)
    (ho : railLabel C n p ≤ railLabel C n q)
    (h : ∀ A ∈ Icc (arcAngle C n i s q) (arcAngle C n i s p), m ≤ cos (A - B)) :
    (m - railK) * (railLabel C n q - railLabel C n p) ≤ railExcess C n s B p q := by
  rw [railLabel_sub_eq_span C hn hp hq, railExcess_subarc C hn B hp hq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (RailArc.excess_ge_of_projection (arc := subarcAngles C n i s p q)
    ((railLabel_le_iff_arcAngle_le C hn hp hq).mp ho) h) ((twoWingChain C n).disk i).radius_pos.le

theorem dist_eq_sin_half_span (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s)
    (ho : railLabel C n p ≤ railLabel C n q) :
    dist p q = 2 * ((twoWingChain C n).disk i).radius * sin ((subarcAngles C n i s p q).span / 2) := by
  rw [RailArc.span, subarcAngles, arcAngle, arcAngle, sub_sub_sub_cancel_left]
  exact Disk.dist_eq_sin_half_arcPos _ s ((mem_arc_iff C).mp hp).1 ((mem_arc_iff C).mp hq).1
    ((railLabel_le_iff_arcPos_le C hn hp hq).mp ho)

theorem chordBound_of_span_le (hw : (markedAngles C n i s).span ≤ 1.508) :
    ChordBound C n (arc C n i s) := by
  have h {a b : Pt} (ha : a ∈ arc C n i s) (hb : b ∈ arc C n i s)
      (ho : railLabel C n a ≤ railLabel C n b) :
      railK * (railLabel C n b - railLabel C n a) ≤ dist a b := by
    rw [railLabel_sub_eq_span C hn ha hb, dist_eq_sin_half_span C hn ha hb ho]
    exact RailArc.subarc_chord hw (arcAngle_mem C ha).2 (arcAngle_mem C hb).1
      ((railLabel_le_iff_arcAngle_le C hn ha hb).mp ho) ((twoWingChain C n).disk i).radius_pos.le
  intro a ha b hb
  rcases le_total (railLabel C n a) (railLabel C n b) with ho | ho
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ho)]
    exact h ha hb ho
  rw [abs_of_nonneg (sub_nonneg.mpr ho), dist_comm]
  exact h hb ha ho

end Subarc

theorem disk_switch (j : Fin n) :
    (twoWingChain C n).disk (rightDisk (switchIndex R j)) = switchDisk R j :=
  (disk_right C n _).trans (CappedWing.switch_occurrence C j).2

theorem pos_switch_entrance (j : Fin n) (s : Side) :
    (twoWingChain C n).pos (tag (rightDisk (switchIndex R j)).castSucc s) =
      (switchGate R j).endpoint s := by
  rw [rightDisk_castSucc, pos_right, CappedWing.pos_gate, CappedWing.gate_switch]

theorem pos_switch_exit (j : Fin n) (s : Side) :
    (twoWingChain C n).pos (tag (rightDisk (switchIndex R j)).succ s) =
      (restartGate R j.succ).endpoint s := by
  rw [rightDisk_succ, pos_right, switchIndex_succ, CappedWing.pos_gate, CappedWing.gate_restart]

theorem pos_terminal_entrance (n : ℕ) (s : Side) :
    (twoWingChain C n).pos (tag (Fin.last _).castSucc s) =
      (restartGate R (Fin.last n)).endpoint s := by
  change (twoWingChain C n).pos (tag (rightDisk (Fin.last _)).castSucc s) = _
  rw [rightDisk_castSucc, pos_right, CappedWing.pos_gate, CappedWing.gate_last]

theorem markedAngles_switch (j : Fin n) (s : Side) :
    markedAngles C n (rightDisk (switchIndex R j)) s = switchRailArc R j s := by
  obtain ⟨ha, hb⟩ := switchDisk_arcPos R j s
  dsimp only [markedAngles, subarcAngles, arcAngle]
  rw [disk_switch, pos_switch_entrance, pos_switch_exit, ha, hb, sub_sub_cancel, sub_sub_cancel]

theorem markedAngles_terminal (n : ℕ) (s : Side) :
    markedAngles C n (Fin.last _) s = terminalRailArc R n s := by
  obtain ⟨ha, hb⟩ := terminalDisk_arcPos C n s
  dsimp only [markedAngles, subarcAngles, arcAngle]
  rw [disk_last, pos_terminal_entrance, Fin.succ_last, tag_last, twoWingChain_sink,
    ha, hb, sub_sub_cancel, sub_sub_cancel]

include hn

theorem switch_chord (j : Fin n) (s : Side) :
    ChordBound C n (arc C n (rightDisk (switchIndex R j)) s) := by
  apply chordBound_of_span_le C hn
  rw [markedAngles_switch, switchRailArc]
  split
  · norm_num [RailArc.span]
  · exact R.switch_arc_bounds.1.2.le

theorem terminal_chord (s : Side) : ChordBound C n (arc C n (Fin.last _) s) := by
  apply chordBound_of_span_le C hn
  rw [markedAngles_terminal, terminalRailArc]
  have ha := wingTerminalControl_mem C n
  split
  · exact (R.terminal_short_arc_bounds ha).1.2.le
  · exact (R.terminal_long_arc_bounds ha).1.2.le

theorem switch_excess_bounds (j : Fin n)
    (hp : p ∈ arc C n (rightDisk (switchIndex R j)) (shortSide (j.val + 1))) :
    let s := shortSide (j.val + 1)
    let a := (switchGate R j).endpoint s
    let b := (restartGate R j.succ).endpoint s
    0 ≤ railExcess C n s 0.60 a p ∧ 0 ≤ railExcess C n s 0.15 p b ∧
      -railExcess C n s 0.15 a p < 0.031 * switchRadius R j := by
  have hz := arcAngle_mem C hp
  have h₁ (B : ℝ) := railExcess_prefix C hn B hp
  have h₂ := railExcess_suffix C hn 0.15 hp
  simp only [markedAngles_switch, switchRailArc_long, disk_switch, pos_switch_entrance,
    pos_switch_exit, show (switchDisk R j).radius = switchRadius R j from rfl] at hz h₁ h₂
  dsimp only
  rw [h₁, h₂, h₁, ← mul_neg, mul_comm 0.031]
  have hr := switchRadius_pos R j
  refine ⟨mul_nonneg hr.le (RailArc.prefix_excess_nonneg hz fun _ => R.switch_prefix_excess_060),
    mul_nonneg hr.le ?_, mul_lt_mul_of_pos_left (R.switch_prefix_loss_015 hz) hr⟩
  rcases hz.1.eq_or_lt with he | hl
  · simp [← he, RailArc.suffix, RailArc.excess, RailArc.projection, RailArc.span]
  exact (R.switch_suffix_excess_015 ⟨hl, hz.2⟩).le

theorem terminalLong_excess_bounds (hp : p ∈ arc C n (Fin.last _) (shortSide (n + 1))) :
    let s := shortSide (n + 1)
    let a := (restartGate R (Fin.last n)).endpoint s
    0 ≤ railExcess C n s 0.68 a p ∧
      -railExcess C n s 0.60 a p < 0.002 * R.cycleWidth n ∧
      -railExcess C n s 0.15 a p < 0.123 * R.cycleWidth n := by
  have hz := arcAngle_mem C hp
  have he (B : ℝ) := railExcess_prefix C hn B hp
  simp only [markedAngles_terminal, (terminalRailArc_sides R n).2, disk_last,
    pos_terminal_entrance, show (terminalDisk C n).radius = terminalRadius R n from rfl] at hz he
  dsimp only
  rw [he, he, he]
  have ha := wingTerminalControl_mem C n
  exact ⟨mul_nonneg (terminalRadius_pos C n).le
      (RailArc.prefix_excess_nonneg hz fun _ => R.terminal_long_prefix_excess_068 ha),
    R.terminal_long_prefix_loss_060 (R.cycleWidth_pos n) ha hz,
    R.terminal_long_prefix_loss_015 (R.cycleWidth_pos n) ha hz⟩

end TwoWingChain
end LowerBound
end DelaunayStretch
