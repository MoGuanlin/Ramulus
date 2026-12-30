module

public import DelaunayStretch.LowerBound.CappedWing
public import DelaunayStretch.LowerBound.ReflectedWing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Ladder Side

namespace TwoWingChain

variable {m : ℕ}

def leftDisk (i : Fin m) : Fin (m + m + 1) := Fin.castAdd (m + 1) i
def rootIndex (m : ℕ) : Fin (m + m + 1) := Fin.natAdd m (0 : Fin (m + 1))
def rightDisk (i : Fin m) : Fin (m + m + 1) := Fin.natAdd m i.succ

def leftLevel (i : Fin (m + 1)) : Fin (m + m + 2) :=
  i.castLE (Nat.succ_le_succ (Nat.le_succ_of_le (Nat.le_add_right m m)))

def rightLevel (i : Fin (m + 1)) : Fin (m + m + 2) := (Fin.natAdd m i).succ

theorem leftDisk_castSucc (i : Fin m) : (leftDisk i).castSucc = leftLevel i.castSucc := rfl
theorem leftDisk_succ (i : Fin m) : (leftDisk i).succ = leftLevel i.succ := rfl
theorem rootIndex_castSucc (m : ℕ) :
    (rootIndex m).castSucc = leftLevel (Fin.last m) := rfl
theorem rootIndex_succ (m : ℕ) : (rootIndex m).succ = rightLevel 0 := rfl
theorem rightDisk_castSucc (i : Fin m) : (rightDisk i).castSucc = rightLevel i.castSucc := rfl
theorem rightDisk_succ (i : Fin m) : (rightDisk i).succ = rightLevel i.succ := rfl

theorem leftLevel_succ (i : Fin m) :
    leftLevel i.succ = (Fin.castAdd m i).castSucc.succ := rfl
theorem rightLevel_castSucc (i : Fin m) :
    rightLevel i.castSucc = (Fin.natAdd m i).castSucc.succ := rfl

theorem diskCases {motive : Fin (m + m + 1) → Prop}
    (left : ∀ i, motive (leftDisk i)) (root : motive (rootIndex m))
    (right : ∀ i, motive (rightDisk i)) (i : Fin (m + m + 1)) : motive i :=
  Fin.addCases (m := m) (n := m + 1) (motive := motive) left
    (Fin.cases (motive := fun j => motive (Fin.natAdd m j)) root right) i

variable {R : ODERootData} (C : LowerNumericCertificate R) (n : ℕ)

def disks : Fin (wingCount R n + wingCount R n + 1) → Disk :=
  Fin.append (m := wingCount R n) (n := wingCount R n + 1)
    (fun i => mirrorDisk (CappedWing.disk C n i.rev))
    (Fin.cons (rootDisk R) (CappedWing.disk C n))

def gate : Fin (wingCount R n + wingCount R n) → PlanarGate :=
  Fin.append (fun i => (CappedWing.gate C n i.rev).mirror) (CappedWing.gate C n)

theorem gate_left (i : Fin (wingCount R n)) :
    gate C n (Fin.castAdd _ i) = (CappedWing.gate C n i.rev).mirror :=
  Fin.append_left _ _ i

theorem gate_right (i : Fin (wingCount R n)) :
    gate C n (Fin.natAdd _ i) = CappedWing.gate C n i :=
  Fin.append_right _ _ i

private theorem disks_left (i : Fin (wingCount R n)) :
    disks C n (leftDisk i) = mirrorDisk (CappedWing.disk C n i.rev) :=
  Fin.append_left _ _ i

private theorem disks_root : disks C n (rootIndex _) = rootDisk R := by
  rw [disks, rootIndex, Fin.append_right, Fin.cons_zero]

private theorem disks_right (i : Fin (wingCount R n)) :
    disks C n (rightDisk i) = CappedWing.disk C n i := by
  rw [disks, rightDisk, Fin.append_right, Fin.cons_succ]

private theorem left_neighbor (i : Fin (wingCount R n)) :
    disks C n (Fin.castAdd (wingCount R n) i).succ =
      mirrorDisk (CappedWing.predecessor C n i.rev) := by
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.rev_last, CappedWing.predecessor_zero, mirror_rootDisk]
    exact disks_root C n
  | cast j =>
    change disks C n (leftDisk j.succ) = _
    rw [disks_left, Fin.rev_succ, Fin.rev_castSucc, CappedWing.predecessor_succ]

private theorem right_neighbor (i : Fin (wingCount R n)) :
    disks C n (Fin.natAdd (wingCount R n) i).castSucc = CappedWing.predecessor C n i := by
  cases i using Fin.cases with
  | zero =>
    rw [CappedWing.predecessor_zero]
    exact disks_root C n
  | succ j =>
    rw [CappedWing.predecessor_succ]
    exact disks_right C n j.castSucc

private theorem joint (j : Fin (wingCount R n + wingCount R n)) :
    let A := disks C n j.castSucc
    let B := disks C n j.succ
    let G := gate C n j
    G.CrossesAxis ∧ A.circle ∩ B.circle = {G.endpoint upper, G.endpoint lower} ∧
      x A.center < x B.center ∧
      |A.radius - B.radius| < dist A.center B.center ∧
      dist A.center B.center < A.radius + B.radius := by
  dsimp only
  cases j using Fin.addCases with
  | left i =>
    have h := CappedWing.pencil C n i.rev
    rw [gate_left, left_neighbor, show (Fin.castAdd (wingCount R n) i).castSucc =
      leftDisk i from rfl, disks_left]
    exact ⟨h.crosses.mirror, h.mirror_crossing, h.mirror_centers, h.mirror_proper_crossing⟩
  | right i =>
    have h := CappedWing.pencil C n i
    rw [gate_right, right_neighbor, show (Fin.natAdd (wingCount R n) i).succ =
      rightDisk i from rfl, disks_right]
    exact ⟨h.crosses, h.crossing, h.centers, h.proper_crossing⟩

private theorem disks_zero : disks C n 0 = sourceDisk C n := by
  change disks C n (leftDisk (0 : Fin (wingCount R n))) = _
  rw [disks_left, Fin.rev_zero, CappedWing.disk_last]
  rfl

private theorem disks_last : disks C n (Fin.last _) = terminalDisk C n :=
  (disks_right C n (Fin.last _)).trans (CappedWing.disk_last C n)

def positions : Tag (wingCount R n + wingCount R n) → Pt
  | .source => leftTerminal R n
  | .gate j s => (gate C n j).endpoint s
  | .sink => rightTerminal R n

def contacts : Fin (wingCount R n + wingCount R n + 2) → Pt :=
  Fin.cons (leftTerminal R n)
    (Fin.snoc (fun j => (gate C n j).contact) (rightTerminal R n))

private theorem contacts_gate (j : Fin (wingCount R n + wingCount R n)) :
    contacts C n j.castSucc.succ = (gate C n j).contact := by
  rw [contacts, Fin.cons_succ, Fin.snoc_castSucc]

private theorem contacts_last : contacts C n (Fin.last _) = rightTerminal R n := by
  rw [← Fin.succ_last, contacts, Fin.cons_succ, Fin.snoc_last]

private theorem positions_left (i : Fin (wingCount R n + 1)) (s : Side) :
    positions C n (tag (leftLevel i) s) = mirrorPoint (CappedWing.pos C n i.rev s) := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.rev_zero, CappedWing.pos_last]
    rfl
  | succ j =>
    rw [leftLevel_succ, tag_gate, positions, gate_left, PlanarGate.mirror_endpoint,
      Fin.rev_succ, CappedWing.pos_gate]

private theorem positions_right (i : Fin (wingCount R n + 1)) (s : Side) :
    positions C n (tag (rightLevel i) s) = CappedWing.pos C n i s := by
  cases i using Fin.lastCases with
  | last =>
    rw [CappedWing.pos_last]
    exact congrArg (positions C n) (tag_last s)
  | cast j =>
    rw [rightLevel_castSucc, tag_gate, positions, gate_right, CappedWing.pos_gate]

private theorem contacts_left (i : Fin (wingCount R n + 1)) :
    contacts C n (leftLevel i) = mirrorPoint (CappedWing.contact C n i.rev) := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.rev_zero, CappedWing.contact_last]
    exact Fin.cons_zero _ _
  | succ j =>
    rw [leftLevel_succ, contacts_gate, gate_left, PlanarGate.mirror_contact,
      Fin.rev_succ, CappedWing.contact_gate]

private theorem contacts_right (i : Fin (wingCount R n + 1)) :
    contacts C n (rightLevel i) = CappedWing.contact C n i := by
  cases i using Fin.lastCases with
  | last =>
    rw [CappedWing.contact_last]
    exact contacts_last C n
  | cast j =>
    rw [rightLevel_castSucc, contacts_gate, gate_right, CappedWing.contact_gate]

private theorem axis (i : Fin (wingCount R n + wingCount R n + 2)) :
    y (contacts C n i) = 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [contacts, Fin.cons_zero]
    exact leftTerminal_axis C n
  | succ j =>
    cases j using Fin.lastCases with
    | last => rw [Fin.succ_last, contacts_last, rightTerminal_axis C n]
    | cast k => rw [contacts_gate, PlanarGate.y_contact]

private theorem progress : StrictMono fun i => x (contacts C n i) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  cases i using diskCases with
  | left j =>
    rw [leftDisk_castSucc, leftDisk_succ, contacts_left, contacts_left]
    exact strictMono_mirror_rev (p := CappedWing.contact C n) (CappedWing.contacts C n)
      Fin.castSucc_lt_succ
  | root =>
    rw [rootIndex_castSucc, rootIndex_succ, contacts_left, contacts_right, Fin.rev_last,
      CappedWing.contact_zero, ← PlanarGate.mirror_contact]
    exact sub_pos.mp ((by norm_num : (0 : ℝ) < 8 / 5).trans (rootDisk_contacts R).2.2)
  | right j =>
    rw [rightDisk_castSucc, rightDisk_succ, contacts_right, contacts_right]
    exact CappedWing.contacts C n Fin.castSucc_lt_succ

private theorem reflected_angles (i : Fin (wingCount R n)) (s : Side) :
    let O := CappedWing.disk C n i
    let a := CappedWing.pos C n i.castSucc s
    let b := CappedWing.pos C n i.succ s
    (mirrorDisk O).arcPos s (mirrorPoint b) = -O.arcPos s b ∧
    (mirrorDisk O).arcPos s (mirrorPoint a) = -O.arcPos s a := by
  have hc := (CappedWing.pencil C n i).chords.2.center_height
  exact ⟨mirrorDisk_arcPos s hc (CappedWing.exit_on C n i s) (CappedWing.pos_height C n _ s),
    mirrorDisk_arcPos s hc (CappedWing.entrance_on C n i s) (CappedWing.pos_height C n _ s)⟩

private theorem ordered (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    (disks C n i).arcPos s (positions C n (tag i.castSucc s)) ≤
      (disks C n i).arcPos s (positions C n (tag i.succ s)) := by
  cases i using diskCases with
  | left j =>
    rw [disks_left, leftDisk_castSucc, leftDisk_succ, positions_left, positions_left,
      Fin.rev_castSucc, Fin.rev_succ, (reflected_angles C n j.rev s).1,
      (reflected_angles C n j.rev s).2, neg_le_neg_iff]
    exact CappedWing.ordered C n j.rev s
  | root =>
    rw [disks_root, rootIndex_castSucc, rootIndex_succ, positions_left, positions_right,
      Fin.rev_last, CappedWing.pos_zero, ← PlanarGate.mirror_endpoint]
    exact rootDisk_ordered R s
  | right j =>
    rw [disks_right, rightDisk_castSucc, rightDisk_succ, positions_right, positions_right]
    exact CappedWing.ordered C n j s

end TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) (n : ℕ)

open TwoWingChain in
def twoWingChain : DiskChain (wingCount R n + wingCount R n) where
  disk := disks C n
  pos := positions C n
  contact := contacts C n
  start := Fin.cons_zero _ _
  finish := by exact contacts_last C n
  axis := by exact axis C n
  source_on := by rw [positions, disks_zero]; exact leftTerminal_on C n
  sink_on := by rw [positions, disks_last]; exact rightTerminal_on C n
  crossing j := by exact (joint C n j).2.1
  straddle j := by exact (joint C n j).1.straddle
  contact_mem j := by
    rw [contacts_gate]
    exact (joint C n j).1.contact_mem
  centers := by exact Fin.strictMono_iff_lt_succ.mpr fun j => (joint C n j).2.2.1
  contacts := by exact progress C n
  ordered := by exact ordered C n

theorem twoWingChain_sink : (twoWingChain C n).pos .sink = rightTerminal R n := rfl

theorem twoWingChain_L : (twoWingChain C n).L = frozenSpan R n := dist_terminals C n

namespace TwoWingChain

theorem disk_left (i : Fin (wingCount R n)) :
    (twoWingChain C n).disk (leftDisk i) = mirrorDisk (CappedWing.disk C n i.rev) :=
  disks_left C n i

theorem disk_root : (twoWingChain C n).disk (rootIndex _) = rootDisk R := disks_root C n

theorem disk_right (i : Fin (wingCount R n)) :
    (twoWingChain C n).disk (rightDisk i) = CappedWing.disk C n i :=
  disks_right C n i

theorem disk_last : (twoWingChain C n).disk (Fin.last _) = terminalDisk C n := disks_last C n

theorem disk_right_neighbor (i : Fin (wingCount R n)) :
    (twoWingChain C n).disk (Fin.natAdd (wingCount R n) i).castSucc =
      CappedWing.predecessor C n i :=
  right_neighbor C n i

theorem pos_left (i : Fin (wingCount R n + 1)) (s : Side) :
    (twoWingChain C n).pos (tag (leftLevel i) s) = mirrorPoint (CappedWing.pos C n i.rev s) :=
  positions_left C n i s

theorem pos_right (i : Fin (wingCount R n + 1)) (s : Side) :
    (twoWingChain C n).pos (tag (rightLevel i) s) = CappedWing.pos C n i s :=
  positions_right C n i s

theorem pos_gate (j : Fin (wingCount R n + wingCount R n)) (s : Side) :
    (twoWingChain C n).pos (.gate j s) = (gate C n j).endpoint s := rfl

theorem proper_crossing (j : Fin (wingCount R n + wingCount R n)) :
    let A := (twoWingChain C n).disk j.castSucc
    let B := (twoWingChain C n).disk j.succ
    |A.radius - B.radius| < dist A.center B.center ∧
      dist A.center B.center < A.radius + B.radius :=
  (joint C n j).2.2.2

theorem rail_left (i : Fin (wingCount R n)) (s : Side) :
    (twoWingChain C n).rail (leftDisk i) s = CappedWing.rail C n i.rev s := by
  rw [DiskChain.rail, disk_left, leftDisk_castSucc, leftDisk_succ, pos_left, pos_left,
    Fin.rev_castSucc, Fin.rev_succ, (reflected_angles C n i.rev s).1,
    (reflected_angles C n i.rev s).2, neg_sub_neg]
  rfl

theorem rail_root (s : Side) :
    (twoWingChain C n).rail (rootIndex _) s =
      gateRail (rootDisk R) (rootLeftGate R) (rootRightGate R) s := by
  rw [DiskChain.rail, disk_root, rootIndex_castSucc, rootIndex_succ, pos_left, pos_right,
    Fin.rev_last, CappedWing.pos_zero, ← PlanarGate.mirror_endpoint]
  rfl

theorem rail_right (i : Fin (wingCount R n)) (s : Side) :
    (twoWingChain C n).rail (rightDisk i) s = CappedWing.rail C n i s := by
  rw [DiskChain.rail, disk_right, rightDisk_castSucc, rightDisk_succ, pos_right, pos_right]
  rfl

end TwoWingChain
end DelaunayStretch.LowerBound
