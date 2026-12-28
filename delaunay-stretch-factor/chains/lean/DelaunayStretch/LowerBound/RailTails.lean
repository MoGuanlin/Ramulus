module

public import DelaunayStretch.LowerBound.FiniteLadders
public import DelaunayStretch.NumericInterface.RailSupport
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration

variable {R : ODERootData} (C : LowerNumericCertificate R) (n : ℕ)

theorem rightWingBlock_circle_mean :
    (rightWingBlock C n).AllSteps fun A O B =>
      let w := gateRail O A.gate B.gate
      A.gate.h / O.radius < 0.9 ∧
      (w upper + w lower) / 2 = O.radius *
        (arcsin (A.gate.h / O.radius) - arcsin (B.gate.h / O.radius)) := by
  rw [rightWingBlock_allSteps]
  constructor
  · intro k i
    let M := meshes R n k
    have hc := (M.control_mem C i.isLt
      (left_mem_Icc.mpr (M.node_strictMono (Nat.lt_succ_self i.val)).le)).2
    rw [FrozenMesh.control, FrozenMesh.interpolant_left] at hc
    have hr : (cellDisk C k i.isLt).radius = M.radius i := rfl
    simp only [meshBlock, meshLevel, Fin.val_castSucc, Fin.val_succ, hr,
      (cellDisk_rail_balance C k i.isLt).1, nodeGate_h, FrozenMesh.cellFlow,
      FrozenMesh.control, FrozenMesh.interpolant_left, FrozenMesh.interpolant_right]
    exact ⟨hc, rfl⟩
  · intro j
    have hr : (switchDisk R j).radius = switchRadius R j := rfl
    simp only [switchLevel, restartLevel, (switchDisk_rail_balance R j).1, hr,
      switchGate_h, restartGate_succ_h, mul_div_cancel_left₀ _ (switchRadius_pos R j).ne']
    exact ⟨R.switch_controls.2.2.1, rfl⟩

namespace CappedWing

theorem rail_mean_le (i : Fin (cellCount R n + n)) :
    (rail C n i.castSucc upper + rail C n i.castSucc lower) / 2 ≤
      2.5 * ((gate C n i.castSucc).h - (gate C n i.succ).h) := by
  obtain ⟨hc, hm⟩ := rightWingBlock_circle_mean C n i
  have hw := (rightWingBlock_widths C n i.castSucc_lt_succ).le
  rw [rail_castSucc, rail_castSucc, WingBlock.rail, WingBlock.rail, hm]
  exact (circle_mean_le ((rightWingBlock C n).disk i).radius_pos
    ((rightWingBlock C n).crossesAxis i.succ).1.le hw hc.le).trans
      (mul_le_mul_of_nonneg_right tailMeanMultiplier_mem.2.le (sub_nonneg.mpr hw))

theorem remaining_mean_lt (i : Fin (wingCount R n)) :
    (remaining C n i.castSucc upper + remaining C n i.castSucc lower) / 2 <
      2.5 * (gate C n i).h := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [remaining_last_gate, remaining_last_gate, gate_last, restartGate_h, Fin.val_last]
    exact (terminalDisk_mean_lt C n).trans
      (mul_lt_mul_of_pos_right (by norm_num) (R.cycleWidth_pos n))
  | cast i ih =>
    rw [remaining_step, remaining_step, ← Fin.castSucc_succ]
    linarith only [ih, rail_mean_le C n i]

theorem remaining_gap (i : Fin (wingCount R n)) :
    |remaining C n i.castSucc upper - remaining C n i.castSucc lower| =
      2 * (gate C n i).h := by
  rw [remaining_rung, pos_gate, pos_gate, PlanarGate.rung_length _ (pencil C n i).crosses.1]

end CappedWing

theorem twoWingChain_P_bounds :
    (twoWingChain C n).P ≤ 7 * R.D ∧ 7 * R.D < 6 := by
  have hm := CappedWing.remaining_mean_lt C n 0
  rw [Fin.castSucc_zero, CappedWing.remaining_zero, CappedWing.remaining_zero,
    CappedWing.gate_zero] at hm
  change (rightWingRail C n upper + rightWingRail C n lower) / 2 < 2.5 * R.D at hm
  rw [twoWingChain_P]
  exact ⟨by linarith only [hm, rightWingRail_root_sum C n upper,
    rightWingRail_root_sum C n lower, (rootDisk_rail_balance R).1],
    by linarith only [R.D_bounds.2]⟩

theorem restartCount_strictMono (R : ODERootData) (n : ℕ) :
    StrictMono (restartCount R (n := n)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  rw [restartCount_succ]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

variable {n}

def restartIndex (R : ODERootData) (k : Fin (n + 1)) : Fin (wingCount R n) :=
  ⟨restartCount R k, Nat.lt_succ_of_le
    (((restartCount_strictMono R n).monotone (Fin.le_last k)).trans_eq (restartCount_last R n))⟩

theorem restartIndex_strictMono (R : ODERootData) (n : ℕ) :
    StrictMono (restartIndex R (n := n)) :=
  fun _ _ h => restartCount_strictMono R n h

theorem restartIndex_last (R : ODERootData) (n : ℕ) :
    restartIndex R (Fin.last n) = Fin.last _ :=
  Fin.ext (restartCount_last R n)

private theorem restartBlock_contains (l : Fin (n + 1)) :
    ∀ k ≤ l, ∃ i : Fin (restartCount R l + 1), i.val = restartCount R k ∧
      (restartBlock C l).level i = restartLevel R k := by
  induction l using Fin.induction with
  | zero =>
    intro k hk
    obtain rfl := le_antisymm hk (Fin.zero_le k)
    exact ⟨Fin.last _, rfl, restartBlock_exit C _⟩
  | succ j ih =>
    intro k hk
    rcases hk.eq_or_lt with rfl | h
    · exact ⟨Fin.last _, rfl, restartBlock_exit C _⟩
    obtain ⟨i, hi, he⟩ := ih k (Fin.le_castSucc_iff.mpr h)
    exact ⟨WingBlock.leftLevel _ i, hi,
      (WingBlock.join_level_left _ _ (restartBlock_canJoin C j) i).trans he⟩

theorem WingBlock.cast_level {m l : ℕ} (B : WingBlock m) (h : m = l) (i : Fin (m + 1)) :
    (B.cast h).level (i.cast (congrArg Nat.succ h)) = B.level i := by
  subst l
  rfl

theorem rightWingBlock_level_restart (k : Fin (n + 1)) :
    (rightWingBlock C n).level (restartIndex R k) = restartLevel R k := by
  obtain ⟨i, hi, he⟩ := restartBlock_contains C (Fin.last n) k (Fin.le_last k)
  have hi' : restartIndex R k = i.cast (congrArg Nat.succ (restartCount_last R n)) :=
    Fin.ext hi.symm
  rw [rightWingBlock, hi', WingBlock.cast_level, he]

namespace CappedWing

theorem gate_restart (k : Fin (n + 1)) :
    gate C n (restartIndex R k) = restartGate R k :=
  congrArg WingLevel.gate (rightWingBlock_level_restart C k)

theorem remaining_first_switch (hn : 0 < n) :
    let i := restartIndex R (Fin.succ ⟨0, hn⟩)
    remaining C n i.castSucc upper < 0.064 ∧ remaining C n i.castSucc lower < 0.064 := by
  let k := Fin.succ ⟨0, hn⟩
  have hm := remaining_mean_lt C n (restartIndex R k)
  have hd := remaining_gap C n (restartIndex R k)
  rw [gate_restart, restartGate_h] at hm hd
  exact C.first_tail_lengths hm.le hd.le

variable {i j : Fin (wingCount R n)} {s : Side} {p : Pt}

theorem mem_arc_iff :
    p ∈ arc C n j s ↔ p ∈ (disk C n j).circle ∧
      (disk C n j).arcPos s p ∈ Icc ((disk C n j).arcPos s (pos C n j.castSucc s))
        ((disk C n j).arcPos s (pos C n j.succ s)) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ Ioc (-π) π :=
      ⟨(Complex.neg_pi_lt_arg _).trans_le ht.1, ht.2.trans (Complex.arg_le_pi _)⟩
    refine ⟨(disk C n j).arcPoint_mem_circle s t, ?_⟩
    rwa [Disk.arcPos_arcPoint _ _ ht']
  · rintro ⟨hp, ht⟩
    exact ⟨_, ht, (disk C n j).arcPoint_arcPos s hp⟩

theorem dist_add_dist_le_rail (hp : p ∈ arc C n j s) :
    dist (pos C n j.castSucc s) p + dist p (pos C n j.succ s) ≤ rail C n j s := by
  obtain ⟨hc, hl, hu⟩ := (mem_arc_iff C).mp hp
  let O := disk C n j
  refine (add_le_add (O.chord_le_arc s _ _ (entrance_on C n j s) hc hl)
    (O.chord_le_arc s _ _ hc (exit_on C n j s) hu)).trans_eq ?_
  rw [← mul_add, sub_add_sub_cancel']
  rfl

theorem dist_add_remaining_le (s : Side) {a b : Fin (wingCount R n + 1)} (hab : a ≤ b) :
    dist (pos C n a s) (pos C n b s) + remaining C n b s ≤ remaining C n a s := by
  have h : Antitone fun k => dist (pos C n a s) (pos C n k s) + remaining C n k s := by
    apply Fin.antitone_iff_succ_le.mpr
    intro k
    rw [remaining_step]
    linarith only [dist_triangle (pos C n a s) (pos C n k.castSucc s) (pos C n k.succ s),
      chord_le_rail C n k s]
  simpa only [dist_self, zero_add] using h hab

theorem dist_to_terminal_le_remaining (a : Fin (wingCount R n + 1)) (s : Side) :
    dist (pos C n a s) (rightTerminal R n) ≤ remaining C n a s := by
  simpa only [pos_last, remaining_last, add_zero] using dist_add_remaining_le C s (Fin.le_last a)

theorem dist_through_arc_le_remaining (hij : i ≤ j) (hp : p ∈ arc C n j s) :
    dist (pos C n i.castSucc s) p + dist p (rightTerminal R n) ≤ remaining C n i.castSucc s := by
  have h := dist_add_remaining_le C s (Fin.castSucc_le_castSucc_iff.mpr hij)
  rw [remaining_step C n j] at h
  refine (add_le_add (dist_triangle _ (pos C n j.castSucc s) _)
    (dist_triangle _ (pos C n j.succ s) _)).trans ?_
  linarith only [h, dist_add_dist_le_rail C hp, dist_to_terminal_le_remaining C j.succ s]

theorem dist_through_arc_first_switch_lt (hn : 0 < n)
    (hj : restartIndex R (Fin.succ ⟨0, hn⟩) ≤ j) (hp : p ∈ arc C n j s) :
    dist ((restartGate R (Fin.succ ⟨0, hn⟩)).endpoint s) p + dist p (rightTerminal R n) <
      0.064 := by
  have h := dist_through_arc_le_remaining C hj hp
  rw [pos_gate, gate_restart] at h
  apply h.trans_lt
  cases s
  · exact (remaining_first_switch C hn).1
  · exact (remaining_first_switch C hn).2

end CappedWing

end DelaunayStretch.LowerBound
