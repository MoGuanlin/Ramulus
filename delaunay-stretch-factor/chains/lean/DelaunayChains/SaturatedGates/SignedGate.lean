import DelaunayChains.SaturatedGates.GatePencil

noncomputable section
namespace DelaunayChains.SaturatedGates
open Interfaces Ladder Side SignedState

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def gateSign : Bool := decide (0 ≤ C.d j.castSucc.succ)

theorem gateSign_spec (hs : C.IsSigned) :
    (if gateSign C j then 1 else -1) * C.g j.castSucc.succ = C.d j.castSucc.succ := by
  rw [← hs.2 j]
  rcases le_or_gt 0 (C.d j.castSucc.succ) with hd | hd
  · simp [gateSign, hd, abs_of_nonneg hd]
  · simp [gateSign, hd.not_ge, abs_of_neg hd]

def exitState : SignedState :=
  onPencil (gateSign C j) (normalAngle C j) (leftChordAngle C j)

def entranceState : SignedState :=
  onPencil (gateSign C j) (normalAngle C j) (rightChordAngle C j)

theorem rightChordAngle_lt_left :
    rightChordAngle C j < leftChordAngle C j :=
  ((gateCoordinates_left C j).angle_lt_iff (gateCoordinates_right C j)).mpr
    (C.centers j.castSucc_lt_succ)

theorem entrance_diskW_le_exit {U : ℝ} (K : SignedPotentialCriterion U) :
    let c := C.contact j.castSucc.succ
    (entranceState C j).diskW K.H U (C.disk j.succ) c ≤
      (exitState C j).diskW K.H U (C.disk j.castSucc) c :=
  (gateCoordinates_left C j).diskW_le (gateCoordinates_right C j) K (gateSign C j)
    (C.centers j.castSucc_lt_succ)

variable {C j} {i : Fin (n + 1)}

theorem entranceState_spec (hs : C.IsSigned) (hi : j.succ = i) :
    let s := entranceState C j
    let O := C.disk i
    s.Valid (diskAngle O) ∧ s.δ O.radius = C.d i.castSucc ∧
    arcFromLeft O upper (C.pos (tag i.castSucc upper)) = s.qPlus (diskAngle O) ∧
    arcFromLeft O lower (C.pos (tag i.castSucc lower)) = s.qMinus (diskAngle O) := by
  subst i
  have h := gateCoordinates_right C j
  dsimp only
  rw [Fin.castSucc_succ, tag_gate, tag_gate]
  exact ⟨h.onPencil_valid _, (h.onPencil_δ _).trans (gateSign_spec C j hs),
    h.onPencil_positions _⟩

theorem exitState_spec (hs : C.IsSigned) (hi : j.castSucc = i) :
    let s := exitState C j
    let O := C.disk i
    s.Valid (diskAngle O) ∧ s.δ O.radius = C.d i.succ ∧
    arcFromLeft O upper (C.pos (tag i.succ upper)) = s.qPlus (diskAngle O) ∧
    arcFromLeft O lower (C.pos (tag i.succ lower)) = s.qMinus (diskAngle O) := by
  subst i
  have h := gateCoordinates_left C j
  dsimp only
  rw [tag_gate, tag_gate]
  exact ⟨h.onPencil_valid _, (h.onPencil_δ _).trans (gateSign_spec C j hs),
    h.onPencil_positions _⟩

end DelaunayChains.SaturatedGates
