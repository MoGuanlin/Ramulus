module

public import DelaunayStretch.LowerBound.RootDisk
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Side Calibration

structure WingLevel where
  gate : PlanarGate
  sign : ℝ
  mean : ℝ
  abs_sign : |sign| = 1

namespace WingLevel

variable (A : WingLevel)

def signedWidth : ℝ := A.sign * A.gate.h

def label (s : Side) : ℝ := A.mean + sideSign s * A.signedWidth

theorem label_sub : A.label upper - A.label lower = 2 * A.signedWidth := by
  simp only [label, sideSign]
  ring

theorem rung (h : A.gate.CrossesAxis) :
    |A.label upper - A.label lower| = dist (A.gate.endpoint upper) (A.gate.endpoint lower) := by
  rw [A.label_sub, A.gate.rung_length h.1, signedWidth, abs_mul, abs_two, abs_mul,
    A.abs_sign, one_mul, abs_of_pos h.1]

end WingLevel

structure WingStep (A : WingLevel) (O : Disk) (B : WingLevel) : Prop where
  chords : A.gate.IsChord O ∧ B.gate.IsChord O
  progress : x A.gate.contact < x B.gate.contact
  ordered : ∀ s, O.arcPos s (A.gate.endpoint s) ≤ O.arcPos s (B.gate.endpoint s)
  balance :
    let w := gateRail O A.gate B.gate
    (w upper + w lower) / 2 = B.mean - A.mean ∧
      w upper - w lower = 2 * (B.signedWidth - A.signedWidth)

theorem WingStep.rail_eq {A B : WingLevel} {O : Disk} (H : WingStep A O B) (s : Side) :
    gateRail O A.gate B.gate s = B.label s - A.label s := by
  obtain ⟨hm, hd⟩ := H.balance
  cases s <;> simp only [WingLevel.label, sideSign] <;> linarith only [hm, hd]

structure WingBlock (m : ℕ) where
  count_pos : 0 < m
  level : Fin (m + 1) → WingLevel
  disk : Fin m → Disk
  step : ∀ i, WingStep (level i.castSucc) (disk i) (level i.succ)
  pencil : ∀ i j : Fin m, i.succ = j.castSucc →
    (level i.succ).gate.Pencil (disk i) (disk j)

namespace WingBlock

variable {m : ℕ} (B : WingBlock m)

def entry : WingLevel := B.level 0
def exit : WingLevel := B.level (Fin.last m)
def firstDisk : Disk := B.disk ⟨0, B.count_pos⟩
def lastDisk : Disk := B.disk ⟨m - 1, Nat.sub_one_lt B.count_pos.ne'⟩

theorem crossesAxis (i : Fin (m + 1)) : (B.level i).gate.CrossesAxis := by
  cases i using Fin.cases with
  | zero => exact (B.step ⟨0, B.count_pos⟩).chords.1.crosses
  | succ j => exact (B.step j).chords.2.crosses

theorem contacts : StrictMono fun i => x (B.level i).gate.contact :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (B.step i).progress

def rail (i : Fin m) (s : Side) : ℝ :=
  gateRail (B.disk i) (B.level i.castSucc).gate (B.level i.succ).gate s

def railSum (s : Side) : Fin (m + 1) → ℝ := Fin.partialSum fun i => B.rail i s

theorem railSum_succ (s : Side) (i : Fin m) :
    B.railSum s i.succ = B.railSum s i.castSucc + B.rail i s :=
  Fin.partialSum_succ _ i

theorem railSum_last (s : Side) : B.railSum s (Fin.last m) = ∑ i, B.rail i s := by
  rw [railSum, Fin.partialSum, List.take_of_length_le, Fin.sum_ofFn]
  simp

theorem railSum_eq (s : Side) (i : Fin (m + 1)) :
    B.railSum s i = (B.level i).label s - B.entry.label s := by
  induction i using Fin.induction with
  | zero => simp [railSum, entry]
  | succ i ih =>
    rw [B.railSum_succ, ih, rail, (B.step i).rail_eq]
    ring

end WingBlock

variable {R : ODERootData} {n : ℕ}

def meshLevel (R : ODERootData) (k : Fin (n + 1)) (i : ℕ) : WingLevel :=
  ⟨nodeGate R k i, meshSign k, (meshStart R k).H + ((meshes R n k).nodeFlow i).H,
    abs_meshSign k⟩

theorem meshLevel_zero (R : ODERootData) (k : Fin (n + 1)) :
    meshLevel R k 0 = ⟨nodeGate R k 0, meshSign k, (meshStart R k).H, abs_meshSign k⟩ := by
  simp [meshLevel, FrozenMesh.nodeFlow]

variable (C : LowerNumericCertificate R) (k : Fin (n + 1))

theorem cellDisk_step {i : ℕ} (hi : i < (meshes R n k).count) :
    WingStep (meshLevel R k i) (cellDisk C k hi) (meshLevel R k (i + 1)) := by
  refine ⟨cellDisk_chords C k hi, strictMonoOn_nodeGate_contact C k
    (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i),
    fun s => (cellDisk_ordered C k hi s).le, ?_⟩
  obtain ⟨hm, hd⟩ := cellDisk_rail_balance C k hi
  refine ⟨hm.trans ?_, hd⟩
  rw [← FrozenMesh.railCell_nodeFlow]
  simp only [meshLevel, railCell, RailState.increment, add_sub_add_left_eq_sub]

def meshBlock : WingBlock (meshes R n k).count where
  count_pos := (meshes R n k).count_pos
  level i := meshLevel R k i
  disk i := cellDisk C k i.isLt
  step i := cellDisk_step C k i.isLt
  pencil := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have he : i + 1 = j := congrArg Fin.val hij
    subst j
    exact cellDisk_pencil C k hj

theorem meshBlock_endpoints (s : Side) :
    StrictMono fun i => x (((meshBlock C k).level i).gate.endpoint s) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := (meshes R n k).node_strictMono (Nat.lt_succ_self i.val)
  have hx := strictMonoOn_cellGate_x C k i.isLt s
    (Set.left_mem_Icc.mpr h.le) (Set.right_mem_Icc.mpr h.le) h
  simp only [cellGate_left, cellGate_right] at hx
  exact hx

theorem meshBlock_railSum (s : Side) (i : Fin ((meshes R n k).count + 1)) :
    let M := meshes R n k
    let f := M.nodeFlow i
    (meshBlock C k).railSum s i =
      f.H + sideSign s * (meshSign k * f.h - meshSign k * M.u) := by
  intro M f
  rw [WingBlock.railSum_eq]
  change (meshLevel R k i).label s - (meshLevel R k 0).label s = _
  have hu : (nodeGate R k 0).h = M.u := by
    rw [nodeGate_h, FrozenMesh.node_zero, FrozenMesh.width, railWidth_start]
  have hi : (nodeGate R k i).h = f.h := nodeGate_h R k i
  rw [meshLevel_zero]
  simp only [WingLevel.label, WingLevel.signedWidth, meshLevel, hu, hi]
  ring

theorem meshBlock_railSum_lengths (s : Side) (i : Fin ((meshes R n k).count + 1)) :
    let M := meshes R n k
    let f := M.nodeFlow i
    (meshBlock C k).railSum s i =
      if sideSign s = meshSign k then f.shortLength M.u else f.longLength M.u := by
  rw [meshBlock_railSum]
  rcases eq_or_eq_neg_of_abs_eq (abs_meshSign k) with he | he <;> cases s <;>
    norm_num [he, sideSign, RailState.shortLength, RailState.longLength] <;> ring

theorem meshBlock_total (s : Side) :
    let M := meshes R n k
    (∑ i, (meshBlock C k).rail i s) =
      if sideSign s = meshSign k then M.frozenEnd.shortLength M.u
      else M.frozenEnd.longLength M.u := by
  rw [← WingBlock.railSum_last]
  exact meshBlock_railSum_lengths C k s (Fin.last _)

def rootRightLevel (R : ODERootData) : WingLevel :=
  ⟨rootRightGate R, 1, 0, abs_one⟩

def restartLevel (R : ODERootData) (k : Fin (n + 1)) : WingLevel :=
  ⟨restartGate R k, (-1) ^ k.val, (restart R FrozenMesh.frozenEnd k).H, abs_neg_one_pow _⟩

def switchLevel (R : ODERootData) (j : Fin n) : WingLevel :=
  ⟨switchGate R j, (-1) ^ j.val, (switchInput R j).H, abs_neg_one_pow _⟩

theorem prefixBlock_entry (n : ℕ) :
    (meshBlock C (n := n) 0).entry = rootRightLevel R := by
  change meshLevel R (n := n) 0 0 = _
  rw [meshLevel_zero, prefix_start_gate]
  rfl

theorem prefixBlock_exit (n : ℕ) :
    (meshBlock C (n := n) 0).exit = restartLevel R (n := n) 0 := by
  change meshLevel R (n := n) 0 (prefixMesh R n).count = _
  rw [meshLevel, prefix_end_gate, restartLevel, restart_zero]
  rfl

theorem cycleBlock_entry (j : Fin n) :
    (meshBlock C j.succ).entry = restartLevel R j.castSucc := by
  change meshLevel R j.succ 0 = _
  rw [meshLevel_zero, cycle_start_gate]
  rfl

theorem cycleBlock_exit (j : Fin n) :
    (meshBlock C j.succ).exit = switchLevel R j := rfl

theorem meshBlock_at_break (hn : 0 < n) :
    let P := meshBlock C (n := n) 0
    let B := meshBlock C (Fin.succ ⟨0, hn⟩)
    P.exit = B.entry ∧ P.exit.gate.Pencil P.lastDisk B.firstDisk := by
  intro P B
  have he : P.exit = B.entry := (prefixBlock_exit C n).trans (cycleBlock_entry C ⟨0, hn⟩).symm
  refine ⟨he, ?_⟩
  rw [he]
  exact cellDisk_pencil_at_break C hn

variable (j : Fin n)
include C

theorem cycleBlock_pencil_in :
    (switchLevel R j).gate.Pencil (meshBlock C j.succ).lastDisk (switchDisk R j) :=
  switchDisk_pencil_in C j

theorem cycleBlock_pencil_out (hj : j.val + 1 < n) :
    let l : Fin n := ⟨j.val + 1, hj⟩
    (restartLevel R j.succ).gate.Pencil (switchDisk R j) (meshBlock C l.succ).firstDisk :=
  switchDisk_pencil_out C j hj

theorem switchDisk_step :
    WingStep (switchLevel R j) (switchDisk R j) (restartLevel R j.succ) := by
  refine ⟨switchDisk_chords C j, switchDisk_contact_lt C j, switchDisk_ordered R j, ?_⟩
  obtain ⟨hm, hd⟩ := switchDisk_rail_balance R j
  refine ⟨hm.trans ?_, hd⟩
  rw [restartLevel, restart_succ, switchLevel, switchInput]
  simp only [advance, add_sub_cancel_left]

end DelaunayStretch.LowerBound
