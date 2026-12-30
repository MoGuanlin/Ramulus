module

public import DelaunayStretch.LowerBound.WingAssembly
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Set Side Calibration

theorem WingBlock.pencil_between {m : ℕ} (B : WingBlock m) {L T : Disk}
    (hl : B.entry.gate.Pencil L B.firstDisk) (hr : B.exit.gate.Pencil B.lastDisk T)
    (i : Fin (m + 1)) :
    (B.level i).gate.Pencil (Fin.cons (α := fun _ => Disk) L B.disk i)
      (Fin.snoc (α := fun _ => Disk) B.disk T i) := by
  cases m with
  | zero => exact absurd B.count_pos (Nat.lt_irrefl 0)
  | succ m =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.snoc_apply_zero]
      exact hl
    | succ i =>
      rw [Fin.cons_succ]
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_last]
        exact hr
      | cast j =>
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact B.pencil j.castSucc j.succ (Fin.castSucc_succ j).symm

abbrev wingCount (R : ODERootData) (n : ℕ) := cellCount R n + n + 1

namespace CappedWing

variable {R : ODERootData} (C : LowerNumericCertificate R) (n : ℕ)

def disk : Fin (wingCount R n) → Disk :=
  Fin.snoc (rightWingBlock C n).disk (terminalDisk C n)

def predecessor : Fin (wingCount R n) → Disk :=
  Fin.cons (rootDisk R) (rightWingBlock C n).disk

def gate (i : Fin (wingCount R n)) : PlanarGate := ((rightWingBlock C n).level i).gate

theorem disk_castSucc (i : Fin (cellCount R n + n)) :
    disk C n i.castSucc = (rightWingBlock C n).disk i :=
  Fin.snoc_castSucc _ _ _

theorem disk_zero : disk C n 0 = (rightWingBlock C n).firstDisk :=
  disk_castSucc C n ⟨0, (rightWingBlock C n).count_pos⟩

theorem disk_last : disk C n (Fin.last _) = terminalDisk C n := Fin.snoc_last _ _

theorem predecessor_zero : predecessor C n 0 = rootDisk R := Fin.cons_zero _ _

theorem predecessor_succ (i : Fin (cellCount R n + n)) :
    predecessor C n i.succ = disk C n i.castSucc := by
  rw [predecessor, Fin.cons_succ, disk_castSucc]

theorem predecessor_last : predecessor C n (Fin.last _) = terminalParent C n := by
  let B := rightWingBlock C n
  let i : Fin (cellCount R n + n) := ⟨_, Nat.sub_one_lt B.count_pos.ne'⟩
  have hi : i.succ = Fin.last _ := Fin.ext (Nat.sub_add_cancel B.count_pos)
  rw [← hi, predecessor_succ, disk_castSucc]
  exact rightWingBlock_lastDisk C n

theorem gate_zero : gate C n 0 = rootRightGate R :=
  congrArg WingLevel.gate (rightWingBlock_entry C n)

theorem gate_last : gate C n (Fin.last _) = restartGate R (Fin.last n) :=
  congrArg WingLevel.gate (rightWingBlock_exit C n)

theorem pencil (i : Fin (wingCount R n)) :
    (gate C n i).Pencil (predecessor C n i) (disk C n i) :=
  (rightWingBlock C n).pencil_between (rightWingBlock_pencil_in C n)
    (rightWingBlock_pencil_out C n) i

theorem pencil_succ (i : Fin (cellCount R n + n)) :
    (gate C n i.succ).Pencil (disk C n i.castSucc) (disk C n i.succ) := by
  rw [← predecessor_succ]
  exact pencil C n _

theorem centers : StrictMono fun i => x (disk C n i).center :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (pencil_succ C n i).centers

def pos : Fin (wingCount R n + 1) → Side → Pt :=
  Fin.snoc (fun i => (gate C n i).endpoint) (fun _ => rightTerminal R n)

def contact : Fin (wingCount R n + 1) → Pt :=
  Fin.snoc (fun i => (gate C n i).contact) (rightTerminal R n)

theorem pos_gate (i : Fin (wingCount R n)) (s : Side) :
    pos C n i.castSucc s = (gate C n i).endpoint s := by
  rw [pos, Fin.snoc_castSucc]

theorem pos_zero (s : Side) : pos C n 0 s = (rootRightGate R).endpoint s := by
  rw [← gate_zero C n]
  exact pos_gate C n 0 s

theorem pos_last (s : Side) : pos C n (Fin.last _) s = rightTerminal R n := by
  rw [pos, Fin.snoc_last]

theorem contact_gate (i : Fin (wingCount R n)) :
    contact C n i.castSucc = (gate C n i).contact := Fin.snoc_castSucc _ _ _

theorem contact_zero : contact C n 0 = (rootRightGate R).contact := by
  rw [← gate_zero C n]
  exact contact_gate C n 0

theorem contact_last : contact C n (Fin.last _) = rightTerminal R n := Fin.snoc_last _ _

theorem pos_height (i : Fin (wingCount R n + 1)) (s : Side) : 0 ≤ s.height (pos C n i s) := by
  cases i using Fin.lastCases with
  | cast j =>
    rw [pos_gate]
    exact ((pencil C n j).crosses.height_endpoint s).le
  | last =>
    rw [pos_last]
    exact ((s.height_eq_zero_iff _).mpr (rightTerminal_axis C n)).ge

theorem contacts : StrictMono fun i => x (contact C n i) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [contact_gate]
  cases i using Fin.lastCases with
  | cast j =>
    rw [← Fin.castSucc_succ, contact_gate]
    exact ((rightWingBlock C n).step j).progress
  | last =>
    rw [Fin.succ_last, contact_last, gate_last]
    exact sub_pos.mp (rightTerminal_progress C n).1

theorem entrance_on (i : Fin (wingCount R n)) (s : Side) :
    pos C n i.castSucc s ∈ (disk C n i).circle := by
  rw [pos_gate]
  exact (pencil C n i).chords.2.on_circle s

theorem exit_on (i : Fin (wingCount R n)) (s : Side) :
    pos C n i.succ s ∈ (disk C n i).circle := by
  cases i using Fin.lastCases with
  | cast j =>
    rw [← Fin.castSucc_succ, pos_gate]
    exact (pencil_succ C n j).chords.1.on_circle s
  | last =>
    rw [Fin.succ_last, pos_last, disk_last]
    exact rightTerminal_on C n

theorem ordered (i : Fin (wingCount R n)) (s : Side) :
    (disk C n i).arcPos s (pos C n i.castSucc s) ≤ (disk C n i).arcPos s (pos C n i.succ s) := by
  rw [pos_gate]
  cases i using Fin.lastCases with
  | cast j =>
    rw [← Fin.castSucc_succ, pos_gate, disk_castSucc]
    exact ((rightWingBlock C n).step j).ordered s
  | last =>
    rw [Fin.succ_last, pos_last, disk_last, gate_last]
    exact (terminalDisk_ordered C n s).le

def arc (i : Fin (wingCount R n)) (s : Side) : Set Pt :=
  let O := disk C n i
  O.arcPoint s '' Icc (O.arcPos s (pos C n i.castSucc s)) (O.arcPos s (pos C n i.succ s))

theorem arc_castSucc (i : Fin (cellCount R n + n)) (s : Side) :
    arc C n i.castSucc s =
      gateArc (disk C n i.castSucc) (gate C n i.castSucc) (gate C n i.succ) s := by
  rw [arc, ← Fin.castSucc_succ, pos_gate, pos_gate]
  rfl

theorem arc_last (s : Side) :
    let A := terminalRailArc R n s
    arc C n (Fin.last _) s =
      (fun a => (terminalDisk C n).arcPoint s (Real.pi / 2 - a)) '' Icc A.finish A.start := by
  obtain ⟨ha, hb⟩ := terminalDisk_arcPos C n s
  dsimp only [arc]
  rw [pos_gate, gate_last, Fin.succ_last, pos_last, disk_last, ha, hb,
    ← image_image ((terminalDisk C n).arcPoint s) (fun a => Real.pi / 2 - a),
    image_const_sub_Icc]

theorem connecting_caps (i : Fin (cellCount R n + n)) :
    let O := disk C n i.castSucc
    let L := predecessor C n i.castSucc
    let T := disk C n i.succ
    StrongCaps O (O.circle ∩ L.closedDisk) (O.circle ∩ T.closedDisk) ∧
      O.circle \ (L.openDisk ∪ T.openDisk) = ⋃ s, arc C n i.castSucc s := by
  simp only [arc_castSucc]
  apply (pencil C n i.castSucc).connecting_caps (pencil_succ C n i)
  rw [disk_castSucc]
  exact ((rightWingBlock C n).step i).ordered

theorem terminal_caps :
    let O := disk C n (Fin.last _)
    let L := predecessor C n (Fin.last _)
    O.circle \ capInterior O (O.circle ∩ L.closedDisk) = ⋃ s, arc C n (Fin.last _) s := by
  simp only [disk_last, predecessor_last, arc_last]
  exact terminalDisk_remaining_rails C n

def rail (i : Fin (wingCount R n)) (s : Side) : ℝ :=
  let O := disk C n i
  O.radius * (O.arcPos s (pos C n i.succ s) - O.arcPos s (pos C n i.castSucc s))

theorem rail_castSucc (i : Fin (cellCount R n + n)) (s : Side) :
    rail C n i.castSucc s = (rightWingBlock C n).rail i s := by
  rw [rail, ← Fin.castSucc_succ, pos_gate, pos_gate, disk_castSucc]
  rfl

theorem rail_last (s : Side) : rail C n (Fin.last _) s = terminalRail C n s := by
  rw [rail, Fin.succ_last, pos_last, pos_gate, gate_last, disk_last]
  rfl

theorem chord_le_rail (i : Fin (wingCount R n)) (s : Side) :
    dist (pos C n i.castSucc s) (pos C n i.succ s) ≤ rail C n i s :=
  (disk C n i).chord_le_arc s _ _ (entrance_on C n i s) (exit_on C n i s) (ordered C n i s)

theorem rail_nonneg (i : Fin (wingCount R n)) (s : Side) : 0 ≤ rail C n i s :=
  dist_nonneg.trans (chord_le_rail C n i s)

theorem rail_eq_zero_iff (i : Fin (wingCount R n)) (s : Side) :
    rail C n i s = 0 ↔ pos C n i.castSucc s = pos C n i.succ s := by
  constructor
  · exact fun h => dist_le_zero.mp ((chord_le_rail C n i s).trans_eq h)
  · intro h
    simp only [rail, h, sub_self, mul_zero]

def railSum (s : Side) : Fin (wingCount R n + 1) → ℝ := Fin.partialSum fun i => rail C n i s

theorem railSum_zero (s : Side) : railSum C n s 0 = 0 := Fin.partialSum_zero _

theorem railSum_succ (s : Side) (i : Fin (wingCount R n)) :
    railSum C n s i.succ = railSum C n s i.castSucc + rail C n i s :=
  Fin.partialSum_succ _ i

theorem railSum_mono (s : Side) : Monotone (railSum C n s) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [railSum_succ]
  exact le_add_of_nonneg_right (rail_nonneg C n i s)

theorem railSum_castSucc (s : Side) (i : Fin (wingCount R n)) :
    railSum C n s i.castSucc = (rightWingBlock C n).railSum s i := by
  rw [railSum, ← Fin.partialSum_init]
  simp only [Fin.init_def, rail_castSucc, WingBlock.railSum]

theorem railSum_last (s : Side) : railSum C n s (Fin.last _) = rightWingRail C n s := by
  rw [← Fin.succ_last, railSum_succ, railSum_castSucc, WingBlock.railSum_last, rail_last]
  rfl

def remaining (i : Fin (wingCount R n + 1)) (s : Side) : ℝ :=
  rightWingRail C n s - railSum C n s i

theorem remaining_zero (s : Side) : remaining C n 0 s = rightWingRail C n s := by
  rw [remaining, railSum_zero, sub_zero]

theorem remaining_last (s : Side) : remaining C n (Fin.last _) s = 0 := by
  rw [remaining, railSum_last, sub_self]

theorem remaining_step (i : Fin (wingCount R n)) (s : Side) :
    remaining C n i.castSucc s = remaining C n i.succ s + rail C n i s := by
  rw [remaining, remaining, railSum_succ, ← sub_sub, sub_add_cancel]

theorem remaining_last_gate (s : Side) :
    remaining C n (Fin.last _).castSucc s = terminalRail C n s := by
  rw [remaining_step, Fin.succ_last, remaining_last, zero_add, rail_last]

theorem remaining_gate (i : Fin (wingCount R n)) (s : Side) :
    remaining C n i.castSucc s =
      (frozenWing R n).H + R.cycleWidth n * terminalA (wingTerminalControl R n) -
        ((rightWingBlock C n).level i).label s := by
  rw [remaining, railSum_castSucc, WingBlock.railSum_eq, rightWingBlock_entry,
    rootRightLevel_label, rightWingRail_eq]
  ring

theorem remaining_rung (i : Fin (wingCount R n + 1)) :
    |remaining C n i upper - remaining C n i lower| = dist (pos C n i upper) (pos C n i lower) := by
  cases i using Fin.lastCases with
  | cast j =>
    rw [remaining_gate, remaining_gate, sub_sub_sub_cancel_left, abs_sub_comm, pos_gate, pos_gate]
    exact ((rightWingBlock C n).level j).rung (pencil C n j).crosses
  | last =>
    rw [remaining_last, remaining_last, sub_self, abs_zero, pos_last, pos_last, dist_self]

end CappedWing
end DelaunayStretch.LowerBound
