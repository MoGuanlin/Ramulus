module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunPolygon
import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryCell.RunSubdivision

open Real Set TerminalRefinement BoundaryRun
open scoped Fin.NatCast

variable {a b : Option Separator} {C : AuxiliaryCell a b} (P : C.RunSubdivision)

theorem entryAt : a.elim (P.vertex P.entry = 0)
    (fun d => d.IsSide C.center C.radius P.θ P.entry) := by
  cases a with
  | none => exact P.vertex_entry
  | some d =>
    exact Sym2.eq_iff.mpr (.inr ⟨P.vertex_entry,
      (congrArg P.vertex P.lowerStart_eq_zero).trans P.vertex_zero⟩)

theorem exitAt : b.elim (P.vertex P.exit = 1)
    (fun d => d.IsSide C.center C.radius P.θ P.exit) := by
  cases b with
  | none => exact P.vertex_exit
  | some d =>
    exact Sym2.eq_iff.mpr (.inl ⟨P.vertex_exit,
      (congrArg P.vertex P.upper_last.symm).trans P.vertex_upper_last⟩)

def cell : AuxiliaryCell a b where
  n := P.n
  size := P.three_le_size
  center := C.center
  radius := C.radius
  radius_pos := C.radius_pos
  θ := P.θ
  ordered := P.ordered
  entry := P.entry
  exit := P.exit
  entryAt := P.entryAt
  exitAt := P.exitAt
  lt := C.lt

theorem oppositeAngle_cell_entry (ha : a ≠ none) :
    oppositeAngle P.cell.θ P.cell.entry = oppositeAngle C.θ C.entry :=
  congrArg (· / 2) (P.gap_entry ha)

theorem oppositeAngle_cell_exit (hb : b ≠ none) :
    oppositeAngle P.cell.θ P.cell.exit = oppositeAngle C.θ C.exit :=
  congrArg (· / 2) (P.gap_exit hb)

theorem cell_lowerSteps : P.cell.lowerSteps = P.l := by
  change steps (a.elim P.entry (fun _ => P.entry + 1)) P.exit = P.l
  rw [P.lowerStart_eq_zero, P.steps_lower]

theorem cell_upperSteps : P.cell.upperSteps = P.u := by
  change steps (b.elim P.exit (fun _ => P.exit + 1)) P.entry = P.u
  rw [← P.upper_last, P.steps_upper]

theorem cell_lower (x : Fin (P.l + 1)) :
    P.cell.lower (Fin.cast (congrArg Nat.succ P.cell_lowerSteps.symm) x) = P.lower x := by
  change a.elim P.entry (fun _ => P.entry + 1) + (x.val : P.Vertex) = P.lower x
  rw [P.lowerStart_eq_zero, zero_add]
  rfl

theorem cell_upper (y : Fin (P.u + 1)) :
    P.cell.upper (Fin.cast (congrArg Nat.succ P.cell_upperSteps.symm) y) = P.upper y :=
  (P.upper_eq_sub y).symm

theorem cell_lowerGap (x : Fin P.l) :
    P.cell.lowerGap (Fin.cast P.cell_lowerSteps.symm x) = P.lowerGap x :=
  (congrArg (gap P.θ) (P.cell_lower x.castSucc)).trans (P.gap_lower x)

theorem cell_upperGap (y : Fin P.u) :
    P.cell.upperGap (Fin.cast P.cell_upperSteps.symm y) = P.upperGap y :=
  (congrArg (gap P.θ) (P.cell_upper y.succ)).trans (P.gap_upper y)

theorem sum_chord_cell_lowerGap :
    (∑ x, chord P.cell.radius (P.cell.lowerGap x)) = ∑ x, chord C.radius (P.lowerGap x) := by
  rw [← Equiv.sum_comp (finCongr P.cell_lowerSteps.symm)]
  exact Finset.sum_congr rfl fun x _ => congrArg (chord C.radius) (P.cell_lowerGap x)

theorem sum_chord_cell_upperGap :
    (∑ y, chord P.cell.radius (P.cell.upperGap y)) = ∑ y, chord C.radius (P.upperGap y) := by
  rw [← Equiv.sum_comp (finCongr P.cell_upperSteps.symm)]
  exact Finset.sum_congr rfl fun y _ => congrArg (chord C.radius) (P.cell_upperGap y)

end DelaunayDirect.SaturatedPrice.AuxiliaryCell.RunSubdivision
