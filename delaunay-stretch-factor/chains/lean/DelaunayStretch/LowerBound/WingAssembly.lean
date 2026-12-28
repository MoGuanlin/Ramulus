module

public import DelaunayStretch.LowerBound.FrozenBalance
public import DelaunayStretch.LowerBound.TerminalDisk
public import DelaunayStretch.LowerBound.WingJoin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Side Calibration

variable (R : ODERootData) {n : ℕ}

def restartCount : Fin (n + 1) → ℕ :=
  Fin.induction (motive := fun _ => ℕ) (meshes R n 0).count
    (fun j m => m + ((meshes R n j.succ).count + 1))

theorem restartCount_zero (n : ℕ) :
    restartCount R (n := n) 0 = (meshes R n 0).count := rfl

theorem restartCount_succ (j : Fin n) :
    restartCount R j.succ = restartCount R j.castSucc + ((meshes R n j.succ).count + 1) := rfl

theorem restartCount_eq (k : Fin (n + 1)) :
    restartCount R k = Fin.partialSum (fun l => (meshes R n l).count) k.succ + k.val := by
  induction k using Fin.induction with
  | zero =>
    rw [restartCount_zero, Fin.partialSum_succ, Fin.castSucc_zero, Fin.partialSum_zero,
      zero_add, Fin.val_zero, add_zero]
  | succ j ih =>
    rw [restartCount_succ, ih, Fin.partialSum_succ _ j.succ, Fin.castSucc_succ,
      Fin.val_castSucc, Fin.val_succ]
    omega

theorem restartCount_last (n : ℕ) :
    restartCount R (Fin.last n) = cellCount R n + n := by
  rw [restartCount_eq, Fin.succ_last, Fin.val_last, Fin.partialSum,
    List.take_of_length_le, Fin.sum_ofFn]
  · rfl
  · simp

variable {R} (C : LowerNumericCertificate R)

def assembleToRestart (k : Fin (n + 1)) :
    {B : WingBlock (restartCount R k) //
      ∀ j : Fin n, k = j.castSucc → B.CanJoin (cycleWithSwitch C j)} := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨meshBlock C (n := n) 0, ?_⟩
    rintro ⟨j, hj⟩ h
    have he : 0 = j := congrArg Fin.val h
    subst j
    exact prefix_canJoin_cycle C hj
  | succ j prev =>
    refine ⟨prev.val.join (cycleWithSwitch C j) (prev.property j rfl), fun l h => ?_⟩
    exact (WingBlock.join_canJoin ..).mpr (cycleWithSwitch_canJoin C j l h)

def restartBlock (k : Fin (n + 1)) : WingBlock (restartCount R k) :=
  (assembleToRestart C k).val

theorem restartBlock_canJoin (j : Fin n) :
    (restartBlock C j.castSucc).CanJoin (cycleWithSwitch C j) :=
  (assembleToRestart C j.castSucc).property j rfl

theorem restartBlock_entry (k : Fin (n + 1)) :
    (restartBlock C k).entry = rootRightLevel R := by
  induction k using Fin.induction with
  | zero => exact prefixBlock_entry C n
  | succ j ih => exact (WingBlock.join_entry _ _ (restartBlock_canJoin C j)).trans ih

theorem restartBlock_firstDisk (k : Fin (n + 1)) :
    (restartBlock C k).firstDisk = (meshBlock C (n := n) 0).firstDisk := by
  induction k using Fin.induction with
  | zero => rfl
  | succ j ih => exact (WingBlock.join_firstDisk _ _ (restartBlock_canJoin C j)).trans ih

theorem restartBlock_exit (k : Fin (n + 1)) :
    (restartBlock C k).exit = restartLevel R k := by
  cases k using Fin.cases with
  | zero => exact prefixBlock_exit C n
  | succ j =>
    exact (WingBlock.join_exit _ _ (restartBlock_canJoin C j)).trans (cycleWithSwitch_exit C j)

theorem restartBlock_lastDisk_succ (j : Fin n) :
    (restartBlock C j.succ).lastDisk = switchDisk R j :=
  (WingBlock.join_lastDisk _ _ (restartBlock_canJoin C j)).trans (cycleWithSwitch_lastDisk C j)

theorem restartBlock_terminalParent (n : ℕ) :
    (restartBlock C (Fin.last n)).lastDisk = terminalParent C n := by
  cases n with
  | zero => rfl
  | succ j => exact restartBlock_lastDisk_succ C (Fin.last j)

namespace WingBlock

variable {m k : ℕ} (A : WingBlock m) (B : WingBlock k)

def AllSteps (P : WingLevel → Disk → WingLevel → Prop) : Prop :=
  ∀ i, P (A.level i.castSucc) (A.disk i) (A.level i.succ)

theorem join_allSteps (h : A.CanJoin B) (P : WingLevel → Disk → WingLevel → Prop) :
    (A.join B h).AllSteps P ↔ A.AllSteps P ∧ B.AllSteps P := by
  rw [AllSteps, Fin.forall_fin_add]
  change (∀ i : Fin m, P ((A.join B h).level (leftLevel k i.castSucc))
      ((A.join B h).disk (Fin.castAdd k i)) ((A.join B h).level (leftLevel k i.succ))) ∧
    (∀ i : Fin k, P ((A.join B h).level (Fin.natAdd m i.castSucc))
      ((A.join B h).disk (Fin.natAdd m i)) ((A.join B h).level (Fin.natAdd m i.succ))) ↔ _
  simp only [join_level_left, join_disk_left, join_level_right, join_disk_right, AllSteps]

def cast (h : m = k) : WingBlock k := h ▸ A

variable (h : m = k)

@[simp] theorem cast_entry : (A.cast h).entry = A.entry := by subst k; rfl

@[simp] theorem cast_exit : (A.cast h).exit = A.exit := by subst k; rfl

@[simp] theorem cast_firstDisk : (A.cast h).firstDisk = A.firstDisk := by subst k; rfl

@[simp] theorem cast_lastDisk : (A.cast h).lastDisk = A.lastDisk := by subst k; rfl

@[simp] theorem cast_allSteps (P : WingLevel → Disk → WingLevel → Prop) :
    (A.cast h).AllSteps P ↔ A.AllSteps P := by subst k; rfl

end WingBlock

section Steps

variable (P : WingLevel → Disk → WingLevel → Prop)

theorem cycleWithSwitch_allSteps (j : Fin n) :
    (cycleWithSwitch C j).AllSteps P ↔ (meshBlock C j.succ).AllSteps P ∧
      P (switchLevel R j) (switchDisk R j) (restartLevel R j.succ) := by
  rw [cycleWithSwitch, WingBlock.join_allSteps]
  exact and_congr_right fun _ => Fin.forall_fin_one

theorem restartBlock_allSteps (k : Fin (n + 1)) :
    (restartBlock C k).AllSteps P ↔ (meshBlock C (n := n) 0).AllSteps P ∧
      ∀ j : Fin n, j.val < k.val → (cycleWithSwitch C j).AllSteps P := by
  induction k using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, Nat.not_lt_zero, false_implies, implies_true, and_true]
    rfl
  | succ j ih =>
    refine (WingBlock.join_allSteps _ _ (restartBlock_canJoin C j) P).trans ?_
    rw [ih, Fin.val_castSucc, Fin.val_succ, and_assoc]
    refine and_congr_right fun _ => ⟨?_, fun h =>
      ⟨fun l hl => h l (Nat.lt_succ_of_lt hl), h j (Nat.lt_succ_self _)⟩⟩
    rintro ⟨h, hj⟩ l hl
    rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with he | he
    · rwa [Fin.ext he]
    · exact h l he

end Steps

variable (n : ℕ)

def rightWingBlock : WingBlock (cellCount R n + n) :=
  (restartBlock C (Fin.last n)).cast (restartCount_last R n)

theorem rightWingBlock_allSteps (P : WingLevel → Disk → WingLevel → Prop) :
    (rightWingBlock C n).AllSteps P ↔
      (∀ k : Fin (n + 1), (meshBlock C k).AllSteps P) ∧
      ∀ j : Fin n, P (switchLevel R j) (switchDisk R j) (restartLevel R j.succ) := by
  rw [rightWingBlock, WingBlock.cast_allSteps, restartBlock_allSteps, Fin.forall_fin_succ]
  simp only [Fin.val_last, Fin.isLt, forall_true_left, cycleWithSwitch_allSteps, forall_and,
    and_assoc]

theorem rightWingBlock_entry : (rightWingBlock C n).entry = rootRightLevel R := by
  rw [rightWingBlock, WingBlock.cast_entry, restartBlock_entry]

theorem rightWingBlock_exit : (rightWingBlock C n).exit = restartLevel R (Fin.last n) := by
  rw [rightWingBlock, WingBlock.cast_exit, restartBlock_exit]

theorem rightWingBlock_firstDisk :
    (rightWingBlock C n).firstDisk = cellDisk C (n := n) 0 (prefixMesh R n).count_pos := by
  rw [rightWingBlock, WingBlock.cast_firstDisk, restartBlock_firstDisk]
  rfl

theorem rightWingBlock_lastDisk : (rightWingBlock C n).lastDisk = terminalParent C n := by
  rw [rightWingBlock, WingBlock.cast_lastDisk, restartBlock_terminalParent]

theorem rightWingBlock_pencil_in :
    (rightWingBlock C n).entry.gate.Pencil (rootDisk R) (rightWingBlock C n).firstDisk := by
  rw [rightWingBlock_entry, rightWingBlock_firstDisk]
  exact rootDisk_pencil C n

theorem rightWingBlock_pencil_out :
    (rightWingBlock C n).exit.gate.Pencil (rightWingBlock C n).lastDisk (terminalDisk C n) := by
  rw [rightWingBlock_exit, rightWingBlock_lastDisk]
  exact terminalDisk_pencil C n

theorem rightWingBlock_widths :
    StrictAnti fun i => ((rightWingBlock C n).level i).gate.h := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  apply (rightWingBlock_allSteps C n (fun A _ B => B.gate.h < A.gate.h)).mpr
  constructor
  · intro k i
    let M := meshes R n k
    change (nodeGate R k (i.val + 1)).h < (nodeGate R k i.val).h
    rw [nodeGate_h, nodeGate_h]
    exact strictAntiOn_railWidth R.ode M.start_mem M.input.1
      (M.domain (M.node_mem i.isLt.le)) (M.domain (M.node_mem i.isLt))
      (M.node_strictMono (Nat.lt_succ_self _))
  · intro j
    change (restartGate R j.succ).h < (switchGate R j).h
    rw [restartGate_h, Fin.val_succ, switchGate_h, ← (switch_widths R j).2.1]
    exact switch_width_lt R j

theorem rootRightLevel_label (R : ODERootData) (s : Side) :
    (rootRightLevel R).label s = sideSign s * R.D := by
  simp only [WingLevel.label, WingLevel.signedWidth, rootRightLevel, rootRightGate,
    one_mul, zero_add]

theorem rightWingBlock_railSum (s : Side) (i : Fin (cellCount R n + n + 1)) :
    let A := (rightWingBlock C n).level i
    (rightWingBlock C n).railSum s i = A.mean + sideSign s * (A.signedWidth - R.D) := by
  dsimp only
  rw [WingBlock.railSum_eq, rightWingBlock_entry, rootRightLevel_label, WingLevel.label,
    mul_sub, add_sub_assoc]

theorem rightWingBlock_total (s : Side) :
    (∑ i, (rightWingBlock C n).rail i s) =
      (frozenWing R n).H + sideSign s * ((-1) ^ n * R.cycleWidth n - R.D) := by
  rw [← WingBlock.railSum_last, rightWingBlock_railSum, ← WingBlock.exit, rightWingBlock_exit]
  simp only [restartLevel, WingLevel.signedWidth, restartGate_h, Fin.val_last, frozenWing]

theorem rightWingBlock_rail_balance :
    let w := fun s => ∑ i, (rightWingBlock C n).rail i s
    (w upper + w lower) / 2 = (frozenWing R n).H ∧
      w upper - w lower = 2 * ((-1) ^ n * R.cycleWidth n - R.D) := by
  simp only [rightWingBlock_total, sideSign]
  constructor <;> ring

def rightWingRail (s : Side) : ℝ :=
  (∑ i, (rightWingBlock C n).rail i s) + terminalRail C n s

theorem rightWingRail_balance :
    let w := rightWingRail C n
    (w upper + w lower) / 2 =
      (frozenWing R n).H + R.cycleWidth n * terminalA (wingTerminalControl R n) ∧
    w upper - w lower = -2 * R.D := by
  obtain ⟨hm, hd⟩ := rightWingBlock_rail_balance C n
  obtain ⟨ht, he⟩ := terminalDisk_rail_balance C n
  rw [restartGate_h, Fin.val_last] at he
  simp only [rightWingRail]
  exact ⟨by linarith only [hm, ht], by linarith only [hd, he]⟩

theorem rightWingRail_eq (s : Side) :
    rightWingRail C n s =
      (frozenWing R n).H + R.cycleWidth n * terminalA (wingTerminalControl R n) -
        sideSign s * R.D := by
  obtain ⟨hm, hd⟩ := rightWingRail_balance C n
  cases s <;> simp only [sideSign] <;> linarith only [hm, hd]

theorem rightWingRail_root_sum (s : Side) :
    rightWingRail C n s + gateRail (rootDisk R) (rootLeftGate R) (rootRightGate R) s +
      rightWingRail C n s = frozenMean R n := by
  rw [rightWingRail_eq, frozenMean, ODERootData.twoWingMean, wingTerminalControl]
  cases s
  · rw [(rootDisk_rail R).1, sideSign]
    ring
  · rw [(rootDisk_rail R).2, sideSign]
    ring

end DelaunayStretch.LowerBound
