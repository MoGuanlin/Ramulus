module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTiedRuns
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set TerminalRefinement

namespace AuxiliaryCell

variable {a b a' b' : Option Separator} (C : AuxiliaryCell a b)

def reindex (ha : a' = a) (hb : b' = b) : AuxiliaryCell a' b' :=
  { C with
    entryAt := by rw [ha]; exact C.entryAt
    exitAt := by rw [hb]; exact C.exitAt
    lt := by rw [ha, hb]; exact C.lt }

theorem apply_reindex {α : Sort*} (f : ∀ {u v}, AuxiliaryCell u v → α)
    (ha : a' = a) (hb : b' = b) : f (C.reindex ha hb) = f C := by
  subst a' b'
  rfl

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment (n + 1)) (j : Fin (n + 1))
  (h : D.exitAngle j + D.entryAngle j = π)

theorem skipCut_castSucc (i : Fin (n + 1)) :
    j.castSucc.succ.succAbove i.castSucc = (j.succ.succAbove i).castSucc := by
  rw [Fin.succ_castSucc j, Fin.castSucc_succAbove_castSucc]

theorem skipCut_succ (i : Fin (n + 1)) :
    j.castSucc.succ.succAbove i.succ = (j.castSucc.succAbove i).succ :=
  Fin.succ_succAbove_succ _ _

theorem skipCut_internal (k : Fin n) :
    j.castSucc.succ.succAbove k.castSucc.succ = (j.succAbove k).castSucc.succ := by
  rw [skipCut_succ, Fin.castSucc_succAbove_castSucc]

theorem skipCut_left :
    j.castSucc.succ.succAbove j.castSucc = j.castSucc.castSucc := by
  rw [skipCut_castSucc, Fin.succAbove_succ_self]

theorem skipCut_right :
    j.castSucc.succ.succAbove j.succ = j.succ.succ := by
  rw [skipCut_succ, Fin.succAbove_castSucc_self]

theorem sameCell_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    j.castSucc.succAbove i = j.succ.succAbove i := by
  rcases lt_or_gt_of_ne hi with hl | hr
  · rw [Fin.succAbove_castSucc_of_lt _ _ hl, Fin.succAbove_succ_of_le _ _ hl.le]
  · rw [Fin.succAbove_castSucc_of_le _ _ hr.le, Fin.succAbove_succ_of_lt _ _ hr]

theorem skipCut_succ_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    j.castSucc.succ.succAbove i.succ = (j.succ.succAbove i).succ := by
  rw [skipCut_succ, sameCell_of_ne j hi]

def tiedDevelopment : AuxiliaryDevelopment n where
  d a := D.d (j.castSucc.succ.succAbove a)
  none_iff a := by
    rw [D.none_iff, Fin.succAbove_eq_zero_iff j.castSucc.succ_ne_zero,
      Fin.succ_castSucc j, Fin.succAbove_eq_last_iff j.succ.castSucc_ne_last]
  cell i :=
    if hi : i = j then
      (D.tiedCell j h).reindex (congrArg D.d (by rw [hi, skipCut_left]))
        (congrArg D.d (by rw [hi, skipCut_right]))
    else
      (D.cell (j.succ.succAbove i)).reindex (congrArg D.d (skipCut_castSucc j i))
        (congrArg D.d (skipCut_succ_of_ne j hi))

theorem tiedDevelopment_d (a : Fin (n + 2)) :
    (D.tiedDevelopment j h).d a = D.d (j.castSucc.succ.succAbove a) := rfl

theorem tiedDevelopment_cell :
    (D.tiedDevelopment j h).cell j = (D.tiedCell j h).reindex
      (congrArg D.d (skipCut_left j)) (congrArg D.d (skipCut_right j)) := by
  simp [tiedDevelopment]

theorem tiedDevelopment_cell_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    (D.tiedDevelopment j h).cell i = (D.cell (j.succ.succAbove i)).reindex
      (congrArg D.d (skipCut_castSucc j i)) (congrArg D.d (skipCut_succ_of_ne j hi)) := by
  simp only [tiedDevelopment, dite_eq_right hi]

theorem tiedDevelopment_apply {α : Sort*} (f : ∀ {a b}, AuxiliaryCell a b → α) :
    f ((D.tiedDevelopment j h).cell j) = f (D.tiedCell j h) := by
  rw [D.tiedDevelopment_cell]
  exact AuxiliaryCell.apply_reindex _ f _ _

theorem tiedDevelopment_apply_of_ne {α : Sort*} (f : ∀ {a b}, AuxiliaryCell a b → α)
    {i : Fin (n + 1)} (hi : i ≠ j) :
    f ((D.tiedDevelopment j h).cell i) = f (D.cell (j.succ.succAbove i)) := by
  rw [D.tiedDevelopment_cell_of_ne j h hi]
  exact AuxiliaryCell.apply_reindex _ f _ _

theorem tiedDevelopment_separator (k : Fin n) :
    (D.tiedDevelopment j h).separator k = D.separator (j.succAbove k) := by
  apply Option.some.inj
  rw [← d_internal, ← D.d_internal, D.tiedDevelopment_d, skipCut_internal]

theorem tiedDevelopment_exitAngle (k : Fin n) :
    (D.tiedDevelopment j h).exitAngle k = D.exitAngle (j.succAbove k) := by
  unfold exitAngle
  rw [← Fin.castSucc_succAbove_castSucc]
  rcases eq_or_ne k.castSucc j with rfl | hk
  · rw [Fin.succAbove_castSucc_self, D.tiedDevelopment_cell]
    exact D.oppositeAngle_tiedCell_exit _ h
  · rw [sameCell_of_ne j hk, D.tiedDevelopment_cell_of_ne j h hk]
    rfl

theorem tiedDevelopment_entryAngle (k : Fin n) :
    (D.tiedDevelopment j h).entryAngle k = D.entryAngle (j.succAbove k) := by
  unfold entryAngle
  rw [← Fin.succ_succAbove_succ]
  rcases eq_or_ne k.succ j with rfl | hk
  · rw [Fin.succAbove_succ_self, D.tiedDevelopment_cell]
    exact D.oppositeAngle_tiedCell_entry _ h
  · rw [D.tiedDevelopment_cell_of_ne j h hk]
    rfl

theorem tiedDevelopment_hinges_iff (P : Separator → ℝ → ℝ → Prop) :
    (∀ k, P ((D.tiedDevelopment j h).separator k) ((D.tiedDevelopment j h).exitAngle k)
      ((D.tiedDevelopment j h).entryAngle k)) ↔
    ∀ i, i ≠ j → P (D.separator i) (D.exitAngle i) (D.entryAngle i) := by
  simp only [D.tiedDevelopment_separator, D.tiedDevelopment_exitAngle, D.tiedDevelopment_entryAngle]
  refine ⟨fun hp i hi => ?_, fun hp k => hp _ (Fin.succAbove_ne j k)⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
  exact hp k

theorem tiedDevelopment_legal_iff :
    (∀ k, (D.tiedDevelopment j h).exitAngle k + (D.tiedDevelopment j h).entryAngle k ≤ π) ↔
      ∀ i, D.exitAngle i + D.entryAngle i ≤ π := by
  refine (D.tiedDevelopment_hinges_iff j h (fun _ x y => x + y ≤ π)).trans ?_
  refine ⟨fun hp i => ?_, fun hp i _ => hp i⟩
  rcases eq_or_ne i j with rfl | hi
  · exact h.le
  · exact hp i hi

theorem tiedDevelopment_lowerSteps :
    (D.tiedDevelopment j h).boundary.lowerSteps j =
      D.boundary.lowerSteps j.castSucc + D.boundary.lowerSteps j.succ :=
  (D.tiedDevelopment_apply j h AuxiliaryCell.lowerSteps).trans (D.tiedCell_lowerSteps j h)

theorem tiedDevelopment_upperSteps :
    (D.tiedDevelopment j h).boundary.upperSteps j =
      D.boundary.upperSteps j.castSucc + D.boundary.upperSteps j.succ :=
  (D.tiedDevelopment_apply j h AuxiliaryCell.upperSteps).trans (D.tiedCell_upperSteps j h)

theorem tiedDevelopment_lowerSteps_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    (D.tiedDevelopment j h).boundary.lowerSteps i = D.boundary.lowerSteps (j.succ.succAbove i) :=
  D.tiedDevelopment_apply_of_ne j h AuxiliaryCell.lowerSteps hi

theorem tiedDevelopment_upperSteps_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    (D.tiedDevelopment j h).boundary.upperSteps i = D.boundary.upperSteps (j.succ.succAbove i) :=
  D.tiedDevelopment_apply_of_ne j h AuxiliaryCell.upperSteps hi

theorem tiedDevelopment_contractNth {α : Type*} (f : ∀ {a b}, AuxiliaryCell a b → α)
    (op : α → α → α)
    (hf : f (D.tiedCell j h) = op (f (D.cell j.castSucc)) (f (D.cell j.succ))) :
    (fun i => f ((D.tiedDevelopment j h).cell i)) =
      Fin.contractNth j.castSucc op (fun i => f (D.cell i)) := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    exact (D.tiedDevelopment_apply _ h f).trans hf
  · rw [Fin.contractNth_apply_of_ne _ _ _ _ (fun he => hi (Fin.ext he.symm)),
      sameCell_of_ne j hi]
    exact D.tiedDevelopment_apply_of_ne j h f hi

theorem tiedDevelopment_lowerSteps_eq_contractNth :
    (D.tiedDevelopment j h).boundary.lowerSteps =
      Fin.contractNth j.castSucc (· + ·) D.boundary.lowerSteps :=
  D.tiedDevelopment_contractNth j h AuxiliaryCell.lowerSteps (· + ·) (D.tiedCell_lowerSteps j h)

theorem tiedDevelopment_upperSteps_eq_contractNth :
    (D.tiedDevelopment j h).boundary.upperSteps =
      Fin.contractNth j.castSucc (· + ·) D.boundary.upperSteps :=
  D.tiedDevelopment_contractNth j h AuxiliaryCell.upperSteps (· + ·) (D.tiedCell_upperSteps j h)

theorem tiedDevelopment_lowerPoints :
    (fun i => List.ofFn ((D.tiedDevelopment j h).cell i).lowerPoint) =
      Fin.contractNth j.castSucc (fun p q : List ℂ => p.dropLast ++ q)
        (fun i => List.ofFn (D.cell i).lowerPoint) :=
  D.tiedDevelopment_contractNth j h (fun C => List.ofFn C.lowerPoint)
    (fun p q => p.dropLast ++ q) (D.tiedCell_lowerPoint_ofFn j h)

theorem tiedDevelopment_upperPoints :
    (fun i => List.ofFn ((D.tiedDevelopment j h).cell i).upperPoint) =
      Fin.contractNth j.castSucc (fun p q : List ℂ => p.dropLast ++ q)
        (fun i => List.ofFn (D.cell i).upperPoint) :=
  D.tiedDevelopment_contractNth j h (fun C => List.ofFn C.upperPoint)
    (fun p q => p.dropLast ++ q) (D.tiedCell_upperPoint_ofFn j h)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
