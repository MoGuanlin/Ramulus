module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTiedCell

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real
open scoped Fin.NatCast

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem run_steps_lt (h : a ≠ none ∨ b ≠ none) :
    C.lowerSteps < C.n ∧ C.upperSteps < C.n := by
  have ht := C.steps_total
  have hp := C.terminal_steps_pos
  cases a <;> cases b <;> simp [separatorCount] at h ht hp <;> omega

variable {m : ℕ} (f : C.Vertex → Fin (m + 1))
  (hf : ∀ s, f (C.sideStart s + 1) = f (C.sideStart s) + 1)
include hf

theorem map_lower (x : Fin (C.lowerSteps + 1)) :
    f (C.lower x) = f C.lowerStart + (x.val : Fin (m + 1)) := by
  induction x using Fin.induction with
  | zero => simp
  | succ x ih =>
    have hs := hf (.inl x)
    rw [C.sideStart_lower] at hs
    rw [C.lower_step, hs, ih, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      add_assoc]

theorem map_upper (y : Fin (C.upperSteps + 1)) :
    f (C.upper y) = f C.entry - (y.val : Fin (m + 1)) := by
  induction y using Fin.induction with
  | zero => simp
  | succ y ih =>
    have hs := hf (.inr y)
    rw [C.sideStart_upper, C.upper_step, ih, Fin.val_castSucc] at hs
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, eq_sub_iff_add_eq]
    exact hs.symm

end AuxiliaryCell

namespace RunGluing

variable {a b c : ℕ} (e : c = a + b)

def leftIndex (x : Fin (a + 1)) : Fin (c + 1) := ⟨x.val, by omega⟩

def rightIndex (y : Fin (b + 1)) : Fin (c + 1) := ⟨a + y.val, by omega⟩

@[simp] theorem val_leftIndex (x : Fin (a + 1)) : (leftIndex e x).val = x.val := rfl

@[simp] theorem val_rightIndex (y : Fin (b + 1)) : (rightIndex e y).val = a + y.val := rfl

theorem ofFn_join {α : Type*} {f : Fin (c + 1) → α} {p : Fin (a + 1) → α} {q : Fin (b + 1) → α}
    (hl : ∀ x, f (leftIndex e x) = p x) (hr : ∀ y, f (rightIndex e y) = q y) :
    List.ofFn f = (List.ofFn p).dropLast ++ List.ofFn q := by
  subst c
  rw [List.ofFn_succ_last (f := p), List.dropLast_concat,
    List.ofFn_add (n := a) (m := b + 1) (f := f)]
  exact congrArg₂ List.append (congrArg List.ofFn (funext fun i => hl i.castSucc))
    (congrArg List.ofFn (funext hr))

end RunGluing

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)

theorem tiedExitIndex_sideStart (s : (D.cell j.castSucc).Step) :
    D.tiedExitIndex j ((D.cell j.castSucc).sideStart s + 1) =
      D.tiedExitIndex j ((D.cell j.castSucc).sideStart s) + 1 := by
  apply D.tiedExitIndex_add_one
  have hs := ((D.cell j.castSucc).mem_range_sideStart _).mp ⟨s, rfl⟩
  exact hs.2.resolve_left ((D.exit_none_iff _).not.mpr j.castSucc_ne_last)

theorem tiedEntryIndex_sideStart (s : (D.cell j.succ).Step) :
    D.tiedEntryIndex j ((D.cell j.succ).sideStart s + 1) =
      D.tiedEntryIndex j ((D.cell j.succ).sideStart s) + 1 := by
  apply D.tiedEntryIndex_add_one
  have hs := ((D.cell j.succ).mem_range_sideStart _).mp ⟨s, rfl⟩
  exact hs.1.resolve_left ((D.entry_none_iff _).not.mpr j.succ_ne_zero)

theorem tied_lower_join :
    D.tiedExitIndex j (D.cell j.castSucc).exit =
      D.tiedEntryIndex j (D.cell j.succ).lowerStart := by
  have he : (D.cell j.succ).lowerStart = (D.cell j.succ).entry + 1 := by
    simp only [AuxiliaryCell.lowerStart, ← Fin.succ_castSucc, D.d_internal, Option.elim_some]
  rw [he, D.tiedExitIndex_exit, D.tiedEntryIndex_entry_add_one]

theorem tied_upper_join :
    D.tiedExitIndex j (D.cell j.castSucc).upperEnd =
      D.tiedEntryIndex j (D.cell j.succ).entry := by
  have he : (D.cell j.castSucc).upperEnd = (D.cell j.castSucc).exit + 1 := by
    simp only [AuxiliaryCell.upperEnd, D.d_internal, Option.elim_some]
  rw [he, D.tiedExitIndex_exit_add_one, D.tiedEntryIndex_entry]

variable (h : D.exitAngle j + D.entryAngle j = π)

private theorem lower_right_offset (x : Fin ((D.cell j.succ).lowerSteps + 1)) :
    D.tiedEntryIndex j ((D.cell j.succ).lower x) =
      D.tiedExitIndex j (D.cell j.castSucc).lowerStart +
        (((D.cell j.castSucc).lowerSteps + x.val : ℕ) : D.TiedVertex j) := by
  rw [(D.cell j.succ).map_lower _ (D.tiedEntryIndex_sideStart j), ← D.tied_lower_join,
    ← (D.cell j.castSucc).lower_last, (D.cell j.castSucc).map_lower _ (D.tiedExitIndex_sideStart j),
    Fin.val_last, Nat.cast_add, add_assoc]

private theorem upper_right_offset (y : Fin ((D.cell j.succ).upperSteps + 1)) :
    D.tiedEntryIndex j ((D.cell j.succ).upper y) =
      D.tiedExitIndex j (D.cell j.castSucc).entry -
        (((D.cell j.castSucc).upperSteps + y.val : ℕ) : D.TiedVertex j) := by
  rw [(D.cell j.succ).map_upper _ (D.tiedEntryIndex_sideStart j), ← D.tied_upper_join,
    ← (D.cell j.castSucc).upper_last, (D.cell j.castSucc).map_upper _ (D.tiedExitIndex_sideStart j),
    Fin.val_last, Nat.cast_add, sub_add_eq_sub_sub]

theorem tied_run_bounds :
    (D.cell j.castSucc).lowerSteps + (D.cell j.succ).lowerSteps < D.tiedLast j + 1 ∧
    (D.cell j.castSucc).upperSteps + (D.cell j.succ).upperSteps < D.tiedLast j + 1 := by
  have hl := (D.cell j.castSucc).run_steps_lt
    (.inr ((D.exit_none_iff _).not.mpr j.castSucc_ne_last))
  have hr := (D.cell j.succ).run_steps_lt
    (.inl ((D.entry_none_iff _).not.mpr j.succ_ne_zero))
  rw [D.tiedLast_add_one]
  exact ⟨Nat.add_lt_add hl.1 hr.1, Nat.add_lt_add hl.2 hr.2⟩

theorem tiedCell_lowerSteps :
    (D.tiedCell j h).lowerSteps = (D.cell j.castSucc).lowerSteps + (D.cell j.succ).lowerSteps := by
  have he := D.lower_right_offset j (Fin.last _)
  rw [AuxiliaryCell.lower_last, Fin.val_last] at he
  rw [AuxiliaryCell.lowerSteps, D.tiedCell_exit, D.tiedCell_lowerStart]
  dsimp only [tiedCell]
  rw [BoundaryRun.steps, he, add_sub_cancel_left]
  exact Fin.val_cast_of_lt (D.tied_run_bounds j).1

theorem tiedCell_upperSteps :
    (D.tiedCell j h).upperSteps = (D.cell j.castSucc).upperSteps + (D.cell j.succ).upperSteps := by
  have he := D.upper_right_offset j (Fin.last _)
  rw [AuxiliaryCell.upper_last, Fin.val_last] at he
  rw [AuxiliaryCell.upperSteps, D.tiedCell_upperEnd, D.tiedCell_entry]
  dsimp only [tiedCell]
  rw [BoundaryRun.steps, he, sub_sub_cancel]
  exact Fin.val_cast_of_lt (D.tied_run_bounds j).2

open RunGluing

theorem tiedCell_lower_left (x : Fin ((D.cell j.castSucc).lowerSteps + 1)) :
    (D.tiedCell j h).lower (leftIndex (D.tiedCell_lowerSteps j h) x) =
      D.tiedExitIndex j ((D.cell j.castSucc).lower x) := by
  rw [AuxiliaryCell.lower, BoundaryRun.forward, val_leftIndex, D.tiedCell_lowerStart]
  exact ((D.cell j.castSucc).map_lower _ (D.tiedExitIndex_sideStart j) x).symm

theorem tiedCell_lower_right (x : Fin ((D.cell j.succ).lowerSteps + 1)) :
    (D.tiedCell j h).lower (rightIndex (D.tiedCell_lowerSteps j h) x) =
      D.tiedEntryIndex j ((D.cell j.succ).lower x) := by
  rw [AuxiliaryCell.lower, BoundaryRun.forward, val_rightIndex, D.tiedCell_lowerStart]
  exact (D.lower_right_offset j x).symm

theorem tiedCell_upper_left (y : Fin ((D.cell j.castSucc).upperSteps + 1)) :
    (D.tiedCell j h).upper (leftIndex (D.tiedCell_upperSteps j h) y) =
      D.tiedExitIndex j ((D.cell j.castSucc).upper y) := by
  rw [AuxiliaryCell.upper, BoundaryRun.backward, val_leftIndex, D.tiedCell_entry]
  exact ((D.cell j.castSucc).map_upper _ (D.tiedExitIndex_sideStart j) y).symm

theorem tiedCell_upper_right (y : Fin ((D.cell j.succ).upperSteps + 1)) :
    (D.tiedCell j h).upper (rightIndex (D.tiedCell_upperSteps j h) y) =
      D.tiedEntryIndex j ((D.cell j.succ).upper y) := by
  rw [AuxiliaryCell.upper, BoundaryRun.backward, val_rightIndex, D.tiedCell_entry]
  exact (D.upper_right_offset j y).symm

theorem tiedCell_lowerPoint_left (x : Fin ((D.cell j.castSucc).lowerSteps + 1)) :
    (D.tiedCell j h).lowerPoint (leftIndex (D.tiedCell_lowerSteps j h) x) =
      (D.cell j.castSucc).lowerPoint x := by
  rw [AuxiliaryCell.lowerPoint, D.tiedCell_lower_left]
  exact D.tiedVertex_exitIndex j _

theorem tiedCell_lowerPoint_right (x : Fin ((D.cell j.succ).lowerSteps + 1)) :
    (D.tiedCell j h).lowerPoint (rightIndex (D.tiedCell_lowerSteps j h) x) =
      (D.cell j.succ).lowerPoint x := by
  rw [AuxiliaryCell.lowerPoint, D.tiedCell_lower_right]
  exact D.tiedVertex_entryIndex j h _

theorem tiedCell_upperPoint_left (y : Fin ((D.cell j.castSucc).upperSteps + 1)) :
    (D.tiedCell j h).upperPoint (leftIndex (D.tiedCell_upperSteps j h) y) =
      (D.cell j.castSucc).upperPoint y := by
  rw [AuxiliaryCell.upperPoint, D.tiedCell_upper_left]
  exact D.tiedVertex_exitIndex j _

theorem tiedCell_upperPoint_right (y : Fin ((D.cell j.succ).upperSteps + 1)) :
    (D.tiedCell j h).upperPoint (rightIndex (D.tiedCell_upperSteps j h) y) =
      (D.cell j.succ).upperPoint y := by
  rw [AuxiliaryCell.upperPoint, D.tiedCell_upper_right]
  exact D.tiedVertex_entryIndex j h _

theorem tiedCell_lowerPoint_ofFn :
    List.ofFn (D.tiedCell j h).lowerPoint =
      (List.ofFn (D.cell j.castSucc).lowerPoint).dropLast ++
        List.ofFn (D.cell j.succ).lowerPoint :=
  ofFn_join (D.tiedCell_lowerSteps j h) (D.tiedCell_lowerPoint_left j h)
    (D.tiedCell_lowerPoint_right j h)

theorem tiedCell_upperPoint_ofFn :
    List.ofFn (D.tiedCell j h).upperPoint =
      (List.ofFn (D.cell j.castSucc).upperPoint).dropLast ++
        List.ofFn (D.cell j.succ).upperPoint :=
  ofFn_join (D.tiedCell_upperSteps j h) (D.tiedCell_upperPoint_left j h)
    (D.tiedCell_upperPoint_right j h)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
