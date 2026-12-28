module

public import DelaunayStretch.LowerBound.TwoWingChain
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Ladder Side

variable {R : ODERootData} (C : LowerNumericCertificate R) (n : ℕ)

namespace TwoWingChain

theorem railSum_step (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    railSum (twoWingChain C n).weight s i.succ =
      railSum (twoWingChain C n).weight s i.castSucc + (twoWingChain C n).rail i s :=
  Fin.partialSum_succ _ i

theorem railSum_left (i : Fin (wingCount R n + 1)) (s : Side) :
    railSum (twoWingChain C n).weight s (leftLevel i) = CappedWing.remaining C n i.rev s := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.rev_zero, CappedWing.remaining_last]
    exact Fin.partialSum_zero _
  | succ j ih =>
    rw [← leftDisk_succ, railSum_step, leftDisk_castSucc, ih, rail_left,
      Fin.rev_castSucc, Fin.rev_succ, CappedWing.remaining_step]

theorem railSum_right (i : Fin (wingCount R n + 1)) (s : Side) :
    railSum (twoWingChain C n).weight s (rightLevel i) =
      frozenMean R n - CappedWing.remaining C n i s := by
  induction i using Fin.induction with
  | zero =>
    rw [← rootIndex_succ, railSum_step, rootIndex_castSucc, railSum_left, rail_root,
      Fin.rev_last, CappedWing.remaining_zero, eq_sub_iff_add_eq]
    exact rightWingRail_root_sum C n s
  | succ j ih =>
    rw [← rightDisk_succ, railSum_step, rightDisk_castSucc, ih, rail_right,
      CappedWing.remaining_step, ← sub_sub, sub_add_cancel]

theorem railSum_total (s : Side) :
    railSum (twoWingChain C n).weight s (Fin.last _) = frozenMean R n := by
  change railSum _ s (rightLevel (Fin.last (wingCount R n))) = _
  rw [railSum_right, CappedWing.remaining_last, sub_zero]

theorem d_left (i : Fin (wingCount R n + 1)) :
    (twoWingChain C n).d (leftLevel i) =
      CappedWing.remaining C n i.rev upper - CappedWing.remaining C n i.rev lower := by
  rw [DiskChain.d, railSum_left, railSum_left]

theorem d_right (i : Fin (wingCount R n + 1)) :
    (twoWingChain C n).d (rightLevel i) =
      CappedWing.remaining C n i lower - CappedWing.remaining C n i upper := by
  rw [DiskChain.d, railSum_right, railSum_right, sub_sub_sub_cancel_left]

theorem rung (j : Fin (wingCount R n + wingCount R n)) :
    |(twoWingChain C n).d j.castSucc.succ| = (twoWingChain C n).g j.castSucc.succ := by
  cases j using Fin.addCases with
  | left i =>
    rw [← leftLevel_succ, d_left, DiskChain.g, pos_left, pos_left, mirrorPoint_isometry.dist_eq]
    exact CappedWing.remaining_rung C n _
  | right i =>
    rw [← rightLevel_castSucc, d_right, abs_sub_comm, DiskChain.g, pos_right, pos_right]
    exact CappedWing.remaining_rung C n _

end TwoWingChain

open TwoWingChain

theorem twoWingChain_isSigned : (twoWingChain C n).IsSigned := by
  refine ⟨?_, rung C n⟩
  rw [DiskChain.d, railSum_total, railSum_total, sub_self]

theorem twoWingChain_P : (twoWingChain C n).P = frozenMean R n := by
  have h := twoWingChain_isSigned C n
  exact (P_eq_railSum _ (twoWingChain C n).weight_nonneg (sub_eq_zero.mp h.1)
    (fun j => (h.2 j).le)).trans (railSum_total C n upper)

namespace TwoWingChain

theorem railSum_eq_P (s : Side) :
    railSum (twoWingChain C n).weight s (Fin.last _) = (twoWingChain C n).P :=
  (railSum_total C n s).trans (twoWingChain_P C n).symm

def label : Tag (wingCount R n + wingCount R n) → ℝ
  | .source => 0
  | .gate j s => railSum (twoWingChain C n).weight s j.castSucc.succ
  | .sink => (twoWingChain C n).P

theorem label_source : label C n .source = 0 := rfl

theorem label_sink : label C n .sink = (twoWingChain C n).P := rfl

theorem label_tag (i : Fin (wingCount R n + wingCount R n + 2)) (s : Side) :
    label C n (tag i s) = railSum (twoWingChain C n).weight s i := by
  cases i using Fin.cases with
  | zero => exact (Fin.partialSum_zero _).symm
  | succ j =>
    cases j using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last, label_sink, railSum_eq_P]
    | cast k => rw [tag_gate, label]

theorem label_left (i : Fin (wingCount R n + 1)) (s : Side) :
    label C n (tag (leftLevel i) s) = CappedWing.remaining C n i.rev s := by
  rw [label_tag, railSum_left]

theorem label_right (i : Fin (wingCount R n + 1)) (s : Side) :
    label C n (tag (rightLevel i) s) = (twoWingChain C n).P - CappedWing.remaining C n i s := by
  rw [label_tag, railSum_right, twoWingChain_P]

theorem label_reflection (i : Fin (wingCount R n + 1)) (s : Side) :
    label C n (tag (leftLevel i.rev) s) + label C n (tag (rightLevel i) s) =
      (twoWingChain C n).P := by
  rw [label_left, label_right, Fin.rev_rev, add_sub_cancel]

theorem label_rail (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    label C n (tag i.succ s) - label C n (tag i.castSucc s) = (twoWingChain C n).rail i s := by
  rw [label_tag, label_tag, railSum_step, add_sub_cancel_left]

theorem label_mono (s : Side) : Monotone fun i => label C n (tag i s) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [← sub_nonneg, label_rail]
  exact (twoWingChain C n).weight_nonneg (.rail i s)

theorem label_rung (j : Fin (wingCount R n + wingCount R n)) :
    |label C n (.gate j upper) - label C n (.gate j lower)| =
      dist ((twoWingChain C n).pos (.gate j upper)) ((twoWingChain C n).pos (.gate j lower)) := by
  simpa only [DiskChain.d, DiskChain.g, tag_gate, label] using rung C n j

theorem label_edge (e : Edge (wingCount R n + wingCount R n)) :
    |label C n e.left - label C n e.right| = (twoWingChain C n).weight e := by
  cases e with
  | rail i s =>
    rw [Edge.left, Edge.right, abs_sub_comm, label_rail]
    exact abs_of_nonneg ((twoWingChain C n).weight_nonneg (.rail i s))
  | rung j => exact rung C n j

theorem label_edge_eq_iff (e : Edge (wingCount R n + wingCount R n)) :
    label C n e.left = label C n e.right ↔
      (twoWingChain C n).pos e.left = (twoWingChain C n).pos e.right := by
  rw [← sub_eq_zero, ← abs_eq_zero, label_edge]
  constructor
  · exact fun h => dist_le_zero.mp (((twoWingChain C n).dist_le_weight e).trans_eq h)
  · cases e with
    | rail i s =>
      simp only [Edge.left, Edge.right, DiskChain.weight, DiskChain.rail]
      intro h
      rw [h, sub_self, mul_zero]
    | rung j => simp [Edge.left, Edge.right, DiskChain.weight, DiskChain.g]

private theorem tag_repr {m : ℕ} (v : Tag m) : ∃ i s, tag i s = v := by
  cases v with
  | source => exact ⟨0, upper, rfl⟩
  | gate j s => exact ⟨_, _, tag_gate j s⟩
  | sink => exact ⟨_, _, tag_last upper⟩

theorem label_mem (v : Tag (wingCount R n + wingCount R n)) :
    label C n v ∈ Set.Icc 0 (twoWingChain C n).P := by
  obtain ⟨i, s, rfl⟩ := tag_repr v
  simpa only [Set.mem_Icc, tag_zero, tag_last, label_source, label_sink] using
    And.intro (label_mono C n s (Fin.zero_le i)) (label_mono C n s (Fin.le_last i))

end TwoWingChain
end DelaunayStretch.LowerBound
