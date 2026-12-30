module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunCell
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunDistance
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPerimeter
import Mathlib.Logic.Function.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set TerminalRefinement

variable {n M : ℕ}

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n) (i : Fin (n + 1)) (P : (D.cell i).RunSubdivision)

def resubdivide : AuxiliaryDevelopment n where
  d := D.d
  none_iff := D.none_iff
  cell := Function.update D.cell i P.cell

theorem resubdivide_cell : (D.resubdivide i P).cell i = P.cell := by
  simp only [resubdivide, Function.update_self]

theorem resubdivide_cell_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).cell j = D.cell j := by
  simp only [resubdivide, Function.update_of_ne hj]

theorem resubdivide_develop_lowerCut (a : Fin (n + 2)) :
    (D.resubdivide i P).develop ((D.resubdivide i P).boundary.lowerCut a) =
      D.develop (D.boundary.lowerCut a) :=
  ((D.resubdivide i P).develop_lowerCut a).trans (D.develop_lowerCut a).symm

theorem resubdivide_develop_upperCut (a : Fin (n + 2)) :
    (D.resubdivide i P).develop ((D.resubdivide i P).boundary.upperCut a) =
      D.develop (D.boundary.upperCut a) :=
  ((D.resubdivide i P).develop_upperCut a).trans (D.develop_upperCut a).symm

theorem resubdivide_exitAngle (j : Fin n) :
    (D.resubdivide i P).exitAngle j = D.exitAngle j := by
  unfold exitAngle
  rcases eq_or_ne j.castSucc i with rfl | hj
  · rw [D.resubdivide_cell]
    exact P.oppositeAngle_cell_exit ((D.exit_none_iff _).not.mpr j.castSucc_ne_last)
  · rw [D.resubdivide_cell_of_ne i P hj]

theorem resubdivide_entryAngle (j : Fin n) :
    (D.resubdivide i P).entryAngle j = D.entryAngle j := by
  unfold entryAngle
  rcases eq_or_ne j.succ i with rfl | hj
  · rw [D.resubdivide_cell]
    exact P.oppositeAngle_cell_entry ((D.entry_none_iff _).not.mpr j.succ_ne_zero)
  · rw [D.resubdivide_cell_of_ne i P hj]

theorem resubdivide_strictlyLegal_iff :
    (D.resubdivide i P).StrictlyLegal ↔ D.StrictlyLegal := by
  simp only [StrictlyLegal, D.resubdivide_exitAngle, D.resubdivide_entryAngle]

theorem resubdivide_lowerSteps : (D.resubdivide i P).boundary.lowerSteps i = P.l :=
  (congrArg AuxiliaryCell.lowerSteps (D.resubdivide_cell i P)).trans P.cell_lowerSteps

theorem resubdivide_upperSteps : (D.resubdivide i P).boundary.upperSteps i = P.u :=
  (congrArg AuxiliaryCell.upperSteps (D.resubdivide_cell i P)).trans P.cell_upperSteps

theorem resubdivide_lowerSteps_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).boundary.lowerSteps j = D.boundary.lowerSteps j :=
  congrArg AuxiliaryCell.lowerSteps (D.resubdivide_cell_of_ne i P hj)

theorem resubdivide_upperSteps_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).boundary.upperSteps j = D.boundary.upperSteps j :=
  congrArg AuxiliaryCell.upperSteps (D.resubdivide_cell_of_ne i P hj)

theorem resubdivide_charge
    (hl : (D.cell i).lowerSteps ≤ P.l ∧ P.l ≤ max M (D.cell i).lowerSteps)
    (hu : (D.cell i).upperSteps ≤ P.u ∧ P.u ≤ max M (D.cell i).upperSteps) :
    (D.resubdivide i P).boundary.charge M = D.boundary.charge M := by
  apply D.boundary.charge_eq_of_reserved
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [D.resubdivide_lowerSteps]
      exact hl
    · rw [D.resubdivide_lowerSteps_of_ne i P hj]
      exact ⟨le_rfl, le_max_right _ _⟩
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [D.resubdivide_upperSteps]
      exact hu
    · rw [D.resubdivide_upperSteps_of_ne i P hj]
      exact ⟨le_rfl, le_max_right _ _⟩

theorem ofFn_develop_lowerRunVertex :
    List.ofFn (D.develop ∘ D.boundary.lowerRunVertex i) = List.ofFn (D.cell i).lowerPoint :=
  congrArg List.ofFn (funext (D.develop_lower i))

theorem ofFn_develop_upperRunVertex :
    List.ofFn (D.develop ∘ D.boundary.upperRunVertex i) = List.ofFn (D.cell i).upperPoint :=
  congrArg List.ofFn (funext (D.develop_upper i))

theorem resubdivide_lowerPoints_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    List.ofFn ((D.resubdivide i P).develop ∘ (D.resubdivide i P).boundary.lowerRunVertex j) =
      List.ofFn (D.develop ∘ D.boundary.lowerRunVertex j) := by
  rw [ofFn_develop_lowerRunVertex, D.ofFn_develop_lowerRunVertex, D.resubdivide_cell_of_ne i P hj]
  rfl

theorem resubdivide_upperPoints_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    List.ofFn ((D.resubdivide i P).develop ∘ (D.resubdivide i P).boundary.upperRunVertex j) =
      List.ofFn (D.develop ∘ D.boundary.upperRunVertex j) := by
  rw [ofFn_develop_upperRunVertex, D.ofFn_develop_upperRunVertex, D.resubdivide_cell_of_ne i P hj]
  rfl

theorem resubdivide_lowerRunLength_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).boundary.lowerRunLength (D.resubdivide i P).develop j =
      D.boundary.lowerRunLength D.develop j :=
  BoundaryLists.lowerRunLength_eq_of_points (D.resubdivide_lowerPoints_of_ne i P hj)

theorem resubdivide_upperRunLength_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).boundary.upperRunLength (D.resubdivide i P).develop j =
      D.boundary.upperRunLength D.develop j :=
  BoundaryLists.upperRunLength_eq_of_points (D.resubdivide_upperPoints_of_ne i P hj)

theorem resubdivide_lowerRunLength :
    (D.resubdivide i P).boundary.lowerRunLength (D.resubdivide i P).develop i =
      ∑ x, chord (D.cell i).radius (P.lowerGap x) := by
  rw [lowerRunLength_eq_sum_chord, D.resubdivide_cell]
  exact P.sum_chord_cell_lowerGap

theorem resubdivide_upperRunLength :
    (D.resubdivide i P).boundary.upperRunLength (D.resubdivide i P).develop i =
      ∑ y, chord (D.cell i).radius (P.upperGap y) := by
  rw [upperRunLength_eq_sum_chord, D.resubdivide_cell]
  exact P.sum_chord_cell_upperGap

theorem resubdivide_perimeter_sub :
    (D.resubdivide i P).perimeter - D.perimeter =
      ((∑ x, chord (D.cell i).radius (P.lowerGap x)) - D.boundary.lowerRunLength D.develop i) +
      ((∑ y, chord (D.cell i).radius (P.upperGap y)) - D.boundary.upperRunLength D.develop i) := by
  rw [perimeter_eq_sum_runLengths, D.perimeter_eq_sum_runLengths, add_sub_add_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← D.resubdivide_lowerRunLength i P, ← D.resubdivide_upperRunLength i P]
  exact congrArg₂ (· + ·)
    (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun _ _ hj =>
      sub_eq_zero.mpr (D.resubdivide_lowerRunLength_of_ne i P hj))
    (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun _ _ hj =>
      sub_eq_zero.mpr (D.resubdivide_upperRunLength_of_ne i P hj))

end AuxiliaryDevelopment

namespace AuxiliaryTest

variable (T : AuxiliaryTest n) (i : Fin (n + 1)) (P : (T.cell i).RunSubdivision)

def resubdivide : AuxiliaryTest n where
  toAuxiliaryDevelopment := T.toAuxiliaryDevelopment.resubdivide i P
  strictlyLegal := (T.resubdivide_strictlyLegal_iff i P).mpr T.strictlyLegal

theorem resubdivide_toAuxiliaryDevelopment :
    (T.resubdivide i P).toAuxiliaryDevelopment = T.toAuxiliaryDevelopment.resubdivide i P := rfl

theorem resubdivide_separatorSumSq :
    (T.resubdivide i P).separatorSumSq = T.separatorSumSq := rfl

theorem resubdivide_charge
    (hl : (T.cell i).lowerSteps ≤ P.l ∧ P.l ≤ max M (T.cell i).lowerSteps)
    (hu : (T.cell i).upperSteps ≤ P.u ∧ P.u ≤ max M (T.cell i).upperSteps) :
    (T.resubdivide i P).boundary.charge M = T.boundary.charge M :=
  T.toAuxiliaryDevelopment.resubdivide_charge i P hl hu

theorem distance_le_resubdivide
    (hl : T.boundary.lowerRunLength T.develop i ≤ ∑ x, chord (T.cell i).radius (P.lowerGap x))
    (hu : T.boundary.upperRunLength T.develop i ≤ ∑ y, chord (T.cell i).radius (P.upperGap y)) :
    T.distance ≤ (T.resubdivide i P).distance := by
  refine BoundaryLists.terminalDistance_le_of_runLengths_le
    (fun a => (T.resubdivide_develop_lowerCut i P a).symm)
    (fun a => (T.resubdivide_develop_upperCut i P a).symm) ?_ ?_
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · exact hl.trans_eq (T.resubdivide_lowerRunLength _ P).symm
    · exact (T.resubdivide_lowerRunLength_of_ne i P hj).ge
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · exact hu.trans_eq (T.resubdivide_upperRunLength _ P).symm
    · exact (T.resubdivide_upperRunLength_of_ne i P hj).ge

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice
