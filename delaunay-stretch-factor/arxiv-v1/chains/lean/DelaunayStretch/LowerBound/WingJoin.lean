module

public import DelaunayStretch.LowerBound.WingBlock
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Side Calibration

namespace WingBlock

variable {m k : ℕ} (A : WingBlock m) (B : WingBlock k)

abbrev CanJoin : Prop :=
  A.exit = B.entry ∧ A.exit.gate.Pencil A.lastDisk B.firstDisk

def leftLevel (k : ℕ) (i : Fin (m + 1)) : Fin (m + k + 1) :=
  i.castLE (Nat.succ_le_succ (Nat.le_add_right m k))

@[simp] theorem val_leftLevel (k : ℕ) (i : Fin (m + 1)) : (leftLevel k i).val = i.val := rfl

def joinLevel : Fin (m + k + 1) → WingLevel :=
  Fin.append (m := m) (n := k + 1) (fun i => A.level i.castSucc) B.level

private theorem joinLevel_right (i : Fin (k + 1)) :
    A.joinLevel B (Fin.natAdd m i) = B.level i :=
  Fin.append_right _ _ i

variable (h : A.CanJoin B)

private theorem joinLevel_left (he : A.exit = B.entry) (i : Fin (m + 1)) :
    A.joinLevel B (leftLevel k i) = A.level i := by
  cases i using Fin.lastCases with
  | last => exact (A.joinLevel_right B 0).trans he.symm
  | cast j => exact Fin.append_left _ _ j

include h in
private theorem join_step (i : Fin (m + k)) :
    WingStep (A.joinLevel B i.castSucc) (Fin.append A.disk B.disk i)
      (A.joinLevel B i.succ) := by
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    change WingStep (A.joinLevel B (leftLevel k i.castSucc)) _
      (A.joinLevel B (leftLevel k i.succ))
    rw [joinLevel_left A B h.1, joinLevel_left A B h.1]
    exact A.step i
  | right i =>
    rw [Fin.append_right]
    change WingStep (A.joinLevel B (Fin.natAdd m i.castSucc)) _
      (A.joinLevel B (Fin.natAdd m i.succ))
    rw [joinLevel_right, joinLevel_right]
    exact B.step i

include h in
private theorem join_pencil (i j : Fin (m + k)) (hij : i.succ = j.castSucc) :
    (A.joinLevel B i.succ).gate.Pencil (Fin.append A.disk B.disk i)
      (Fin.append A.disk B.disk j) := by
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i i j
    have he : i.val + 1 = j.val := congrArg Fin.val hij
    rw [Fin.append_left, Fin.append_left]
    change (A.joinLevel B (leftLevel k i.succ)).gate.Pencil _ _
    rw [joinLevel_left A B h.1]
    exact A.pencil i j (Fin.ext he)
  · rename_i i j
    have he : i.val + 1 = m + j.val := congrArg Fin.val hij
    have hi : i = ⟨m - 1, Nat.sub_one_lt A.count_pos.ne'⟩ := Fin.ext (by dsimp; omega)
    have hj : j = ⟨0, B.count_pos⟩ := Fin.ext (by dsimp; omega)
    have hl : i.succ = Fin.last m := Fin.ext (by simp; omega)
    rw [Fin.append_left, Fin.append_right]
    change (A.joinLevel B (leftLevel k i.succ)).gate.Pencil _ _
    rw [joinLevel_left A B h.1, hl, hi, hj]
    exact h.2
  · rename_i i j
    have he : m + i.val + 1 = j.val := congrArg Fin.val hij
    omega
  · rename_i i j
    have he : m + (i.val + 1) = m + j.val := congrArg Fin.val hij
    rw [Fin.append_right, Fin.append_right]
    change (A.joinLevel B (Fin.natAdd m i.succ)).gate.Pencil _ _
    rw [joinLevel_right]
    exact B.pencil i j (Fin.ext (Nat.add_left_cancel he))

def join : WingBlock (m + k) where
  count_pos := Nat.add_pos_left A.count_pos k
  level := A.joinLevel B
  disk := Fin.append A.disk B.disk
  step := by exact join_step A B h
  pencil := by exact join_pencil A B h

theorem join_level_left (i : Fin (m + 1)) :
    (A.join B h).level (leftLevel k i) = A.level i :=
  A.joinLevel_left B h.1 i

theorem join_level_right (i : Fin (k + 1)) :
    (A.join B h).level (Fin.natAdd m i) = B.level i :=
  A.joinLevel_right B i

theorem join_disk_left (i : Fin m) :
    (A.join B h).disk (Fin.castAdd k i) = A.disk i :=
  Fin.append_left _ _ i

theorem join_disk_right (i : Fin k) :
    (A.join B h).disk (Fin.natAdd m i) = B.disk i :=
  Fin.append_right _ _ i

theorem join_entry : (A.join B h).entry = A.entry := A.join_level_left B h 0

theorem join_exit : (A.join B h).exit = B.exit := A.join_level_right B h (Fin.last k)

theorem join_firstDisk : (A.join B h).firstDisk = A.firstDisk :=
  A.join_disk_left B h ⟨0, A.count_pos⟩

theorem join_lastDisk : (A.join B h).lastDisk = B.lastDisk := by
  refine Eq.trans (congrArg (A.join B h).disk (Fin.ext ?_))
    (A.join_disk_right B h ⟨k - 1, Nat.sub_one_lt B.count_pos.ne'⟩)
  exact Nat.add_sub_assoc B.count_pos m

theorem join_canJoin {l : ℕ} (D : WingBlock l) :
    (A.join B h).CanJoin D ↔ B.CanJoin D := by
  rw [CanJoin, join_exit, join_lastDisk]

theorem canJoin_join {l : ℕ} (D : WingBlock l) (g : B.CanJoin D) :
    A.CanJoin (B.join D g) ↔ A.CanJoin B := by
  rw [CanJoin, join_entry, join_firstDisk]

theorem join_railSum_right (s : Side) (i : Fin (k + 1)) :
    (A.join B h).railSum s (Fin.natAdd m i) = A.railSum s (Fin.last m) + B.railSum s i := by
  rw [railSum_eq, join_level_right, join_entry, railSum_eq, railSum_eq]
  rw [← exit, h.1, sub_add_sub_cancel']

theorem join_total (s : Side) :
    (∑ i, (A.join B h).rail i s) = (∑ i, A.rail i s) + ∑ i, B.rail i s := by
  rw [← railSum_last, ← railSum_last, ← railSum_last]
  exact A.join_railSum_right B h s (Fin.last k)

def ofStep {X Y : WingLevel} {O : Disk} (H : WingStep X O Y) : WingBlock 1 where
  count_pos := Nat.zero_lt_one
  level := Fin.cases X (fun _ => Y)
  disk _ := O
  step i := by
    rw [Subsingleton.elim i 0]
    exact H
  pencil i j hij := by
    have he : i.val + 1 = j.val := congrArg Fin.val hij
    omega

end WingBlock

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)

section Initial

variable (hn : 0 < n)

def initialBlock : WingBlock ((meshes R n 0).count + (meshes R n (Fin.succ ⟨0, hn⟩)).count) :=
  (meshBlock C (n := n) 0).join (meshBlock C (Fin.succ ⟨0, hn⟩)) (meshBlock_at_break C hn)

theorem initialBlock_entry : (initialBlock C hn).entry = rootRightLevel R := by
  rw [initialBlock, WingBlock.join_entry, prefixBlock_entry]

theorem initialBlock_exit : (initialBlock C hn).exit = switchLevel R ⟨0, hn⟩ := by
  rw [initialBlock, WingBlock.join_exit, cycleBlock_exit]

theorem initialBlock_total (s : Side) :
    let f := frozenInitialBlock R hn
    (∑ i, (initialBlock C hn).rail i s) =
      if s = upper then f.shortLength R.D else f.longLength R.D := by
  have hw : (prefixMesh R n).frozenEnd.h = (cycleMesh R ⟨0, hn⟩).u :=
    (restart_widths R (n := n) 0).1
  have hu : (prefixMesh R n).u = R.D := rfl
  rw [initialBlock, WingBlock.join_total, meshBlock_total, meshBlock_total]
  cases s <;>
    norm_num [meshes, meshSign, sideSign, RailState.shortLength, RailState.longLength,
      frozenInitialBlock, advance, hw, hu] <;> ring

theorem initialBlock_length_bounds :
    (∑ i, (initialBlock C hn).rail i upper) ∈ Set.Ioo (0.175 : ℝ) 0.177 ∧
      (∑ i, (initialBlock C hn).rail i lower) ∈ Set.Ioo (0 : ℝ) 0.89 := by
  have hb := C.initial_block (initial_block_error C hn)
  rw [initialBlock_total, initialBlock_total, ite_eq_left rfl, ite_eq_right (by decide)]
  exact ⟨hb.1, hb.2.1⟩

end Initial

variable (j : Fin n)

def cycleWithSwitch : WingBlock ((meshes R n j.succ).count + 1) :=
  (meshBlock C j.succ).join (WingBlock.ofStep (switchDisk_step C j))
    ⟨cycleBlock_exit C j, cycleBlock_pencil_in C j⟩

theorem cycleWithSwitch_entry : (cycleWithSwitch C j).entry = restartLevel R j.castSucc := by
  rw [cycleWithSwitch, WingBlock.join_entry, cycleBlock_entry]

theorem cycleWithSwitch_exit : (cycleWithSwitch C j).exit = restartLevel R j.succ := by
  rw [cycleWithSwitch, WingBlock.join_exit]
  rfl

theorem cycleWithSwitch_firstDisk :
    (cycleWithSwitch C j).firstDisk = (meshBlock C j.succ).firstDisk := by
  rw [cycleWithSwitch, WingBlock.join_firstDisk]

theorem cycleWithSwitch_lastDisk : (cycleWithSwitch C j).lastDisk = switchDisk R j := by
  rw [cycleWithSwitch, WingBlock.join_lastDisk]
  rfl

theorem prefix_canJoin_cycle (hn : 0 < n) :
    (meshBlock C (n := n) 0).CanJoin (cycleWithSwitch C ⟨0, hn⟩) := by
  rw [cycleWithSwitch, WingBlock.canJoin_join]
  exact meshBlock_at_break C hn

theorem cycleWithSwitch_canJoin (l : Fin n) (h : j.succ = l.castSucc) :
    (cycleWithSwitch C j).CanJoin (cycleWithSwitch C l) := by
  have he : j.val + 1 = l.val := congrArg Fin.val h
  have hj : j.val + 1 < n := he.trans_lt l.isLt
  rw [WingBlock.CanJoin, cycleWithSwitch_exit, cycleWithSwitch_entry, ← h,
    cycleWithSwitch_lastDisk, cycleWithSwitch_firstDisk]
  refine ⟨rfl, ?_⟩
  rw [show l = ⟨j.val + 1, hj⟩ from Fin.ext he.symm]
  exact cycleBlock_pencil_out C j hj

end DelaunayStretch.LowerBound
