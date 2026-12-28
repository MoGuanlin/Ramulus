module

public import DelaunayStretch.LowerBound.OneSideChords
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Side Calibration Ladder

namespace Calibration.RailArc

variable {a : RailArc}

theorem lower_projection_pos (ho : a.finish < a.start)
    (hl : -0.4 ≤ a.finish) (hu : a.start ≤ 1.20) :
    0 < a.projection (π / 2 - 0.4) := by
  rw [projection, sub_pos]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [hl])
    (by linarith only [hu, pi_gt_three]) (sub_lt_sub_right ho _)

theorem lower_projection_nonneg (ho : a.finish ≤ a.start)
    (hl : -0.4 ≤ a.finish) (hu : a.start ≤ 1.20) :
    0 ≤ a.projection (π / 2 - 0.4) := by
  rcases ho.eq_or_lt with he | ht
  · rw [projection, he, sub_self]
  · exact (lower_projection_pos ht hl hu).le

end Calibration.RailArc

namespace LowerBound

def InTerminalCone (s : Side) (p q : Pt) : Prop :=
  0 ≤ railProjection s (π / 2 - 0.4) p q ∧
    railProjection s (π / 4 + π / 2) p q ≤ 0

theorem InTerminalCone.refl (s : Side) (p : Pt) : InTerminalCone s p p := by
  simp [InTerminalCone, railProjection]

theorem InTerminalCone.trans {s : Side} {p q r : Pt}
    (h : InTerminalCone s p q) (h' : InTerminalCone s q r) : InTerminalCone s p r := by
  unfold InTerminalCone
  rw [← railProjection_add s _ p q r, ← railProjection_add s (π / 4 + π / 2) p q r]
  exact ⟨add_nonneg h.1 h'.1, add_nonpos h.2 h'.2⟩

namespace TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {i : Fin (wingCount R n + wingCount R n + 1)} {s : Side} {p q : Pt}

theorem railProjection_transverse_suffix (hp : p ∈ arc C n i s) :
    let Q := twoWingChain C n
    railProjection s (π / 4 + π / 2) p (Q.pos (tag i.succ s)) =
      (Q.disk i).radius * ((markedAngles C n i s).suffix (arcAngle C n i s p)).transverse :=
  railProjection_eq_projection C _ hp (exit_mem_arc C i s)

theorem railProjection_transverse_arc (i : Fin (wingCount R n + wingCount R n + 1))
    (s : Side) :
    let Q := twoWingChain C n
    railProjection s (π / 4 + π / 2) (Q.pos (tag i.castSucc s)) (Q.pos (tag i.succ s)) =
      (Q.disk i).radius * (markedAngles C n i s).transverse :=
  railProjection_transverse_suffix C (entrance_mem_arc C i s)

theorem subarc_lower_projection_nonneg (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s)
    (ho : arcAngle C n i s q ≤ arcAngle C n i s p)
    (hl : -0.4 ≤ arcAngle C n i s q) (hu : arcAngle C n i s p ≤ 1.20) :
    0 ≤ railProjection s (π / 2 - 0.4) p q := by
  rw [railProjection_eq_projection C _ hp hq]
  exact mul_nonneg ((twoWingChain C n).disk i).radius_pos.le
    (RailArc.lower_projection_nonneg ho hl hu)

theorem subarc_lower_projection_pos_iff (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s)
    (ho : arcAngle C n i s q ≤ arcAngle C n i s p)
    (hl : -0.4 ≤ arcAngle C n i s q) (hu : arcAngle C n i s p ≤ 1.20) :
    0 < railProjection s (π / 2 - 0.4) p q ↔ p ≠ q := by
  constructor
  · rintro h rfl
    simp [railProjection] at h
  · intro h
    have ht := ho.lt_of_ne fun he => h (((twoWingChain C n).disk i).arcPos_injOn s
      ((mem_arc_iff C).mp hp).1 ((mem_arc_iff C).mp hq).1 (sub_right_injective he.symm))
    rw [railProjection_eq_projection C _ hp hq]
    exact mul_pos ((twoWingChain C n).disk i).radius_pos (RailArc.lower_projection_pos ht hl hu)

theorem suffix_inTerminalCone (hp : p ∈ arc C n i s)
    (h :
      let a := (markedAngles C n i s).suffix (arcAngle C n i s p)
      (-0.4 : ℝ) ≤ a.finish ∧ a.start ≤ 1.20 ∧ a.transverse ≤ 0) :
    InTerminalCone s p ((twoWingChain C n).pos (tag i.succ s)) := by
  refine ⟨subarc_lower_projection_nonneg C hp (exit_mem_arc C i s)
    (arcAngle_mem C hp).1 h.1 h.2.1, ?_⟩
  rw [railProjection_transverse_suffix C hp]
  exact mul_nonpos_of_nonneg_of_nonpos ((twoWingChain C n).disk i).radius_pos.le h.2.2

theorem root_remainder_inTerminalCone (hn : 0 < n) (hp : p ∈ rootHalf R upper)
    (hb : railLabel C n (upperRightSupport R) ≤ railLabel C n p) :
    InTerminalCone upper p ((rootRightGate R).endpoint upper) := by
  have hz := root_remainder_angle_mem C hn hp hb
  have he : (markedAngles C n (rootIndex _) upper).finish = R.rootEnd := by
    dsimp only [markedAngles, subarcAngles, arcAngle]
    rw [disk_root, rootIndex_succ, pos_right, CappedWing.pos_zero, (rootDisk_arcPos R upper).2]
    rfl
  have h := suffix_inTerminalCone C (rootHalf_subset_arc C n upper hp)
  rw [rootIndex_succ, pos_right, CappedWing.pos_zero] at h
  apply h
  dsimp only [RailArc.suffix]
  rw [he]
  exact ⟨le_trans (by norm_num) R.rootEnd_mem.1.le, hz.2.trans (by norm_num),
    R.root_suffix_transverse hz⟩

theorem switch_suffix_inTerminalCone (j : Fin n)
    (hp : p ∈ arc C n (rightDisk (switchIndex R j)) s) :
    InTerminalCone s p ((restartGate R j.succ).endpoint s) := by
  rcases shortSide_cases j s with rfl | rfl
  · rw [arc_right, CappedWing.arc_switch, switchDisk_tied_arc C j, mem_singleton_iff] at hp
    rw [hp, (switchDisk_endpoint_eq_iff C j _).mpr rfl]
    exact InTerminalCone.refl _ _
  rw [← pos_switch_exit C]
  refine suffix_inTerminalCone C hp ?_
  have hz := arcAngle_mem C hp
  rw [markedAngles_switch, switchRailArc_long] at hz ⊢
  obtain ⟨hx, hy⟩ := R.switch_angles
  exact ⟨le_trans (by norm_num) hy.1.le, hz.2.trans (hx.2.le.trans (by norm_num)),
    R.switch_suffix_transverse hz⟩

include C in
theorem switch_transverse_eq (j : Fin n) :
    let s := shortSide (j.val + 1)
    railProjection s (π / 4 + π / 2) ((switchGate R j).endpoint s)
      ((restartGate R j.succ).endpoint s) = switchRadius R j * R.switchArc.transverse := by
  have he := railProjection_transverse_arc C (rightDisk (switchIndex R j)) (shortSide (j.val + 1))
  dsimp only at he
  rw [pos_switch_entrance, pos_switch_exit, disk_switch, markedAngles_switch,
    switchRailArc_long] at he
  exact he

include C in
theorem switch_transverse_lt (j : Fin n) :
    let s := shortSide (j.val + 1)
    railProjection s (π / 4 + π / 2) ((switchGate R j).endpoint s)
      ((restartGate R j.succ).endpoint s) < -0.57 * switchRadius R j := by
  dsimp only
  rw [switch_transverse_eq C j, mul_comm (-0.57)]
  exact mul_lt_mul_of_pos_left R.switch_transverse_lt (switchRadius_pos R j)

theorem terminal_suffix_inTerminalCone (hp : p ∈ arc C n (Fin.last _) s) :
    InTerminalCone s p (rightTerminal R n) := by
  have h := suffix_inTerminalCone C hp
  rw [Fin.succ_last, tag_last, twoWingChain_sink] at h
  apply h
  have hz := arcAngle_mem C hp
  have ha := wingTerminalControl_mem C n
  rw [markedAngles_terminal] at hz ⊢
  rcases shortSide_cases n s with rfl | rfl
  · rw [(terminalRailArc_sides R n).1] at hz ⊢
    obtain ⟨hx, hy⟩ := R.terminal_short_angles ha
    exact ⟨le_trans (by norm_num) hy.1.le, hz.2.trans (hx.2.le.trans (by norm_num)),
      R.terminal_short_suffix_transverse ha hz⟩
  · rw [(terminalRailArc_sides R n).2] at hz ⊢
    obtain ⟨hx, hy⟩ := R.terminal_long_angles ha
    exact ⟨le_trans (by norm_num) hy.1.le, hz.2.trans (hx.2.le.trans (by norm_num)),
      R.terminal_long_suffix_transverse ha hz⟩

end TwoWingChain
end LowerBound
end DelaunayStretch
