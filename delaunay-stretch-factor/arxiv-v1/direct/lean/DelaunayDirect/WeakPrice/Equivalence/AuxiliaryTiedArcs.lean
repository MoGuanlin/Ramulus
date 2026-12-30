module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryHinges
import DelaunayDirect.UpperDirect.TerminalCyclicExtrema
import Mathlib.Order.Interval.Set.Image
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set TerminalRefinement

namespace BoundaryRun

variable {n : ℕ} (i : Fin (n + 1))

def arcIndex : Equiv.Perm (Fin (n + 1)) := Equiv.addLeft (i + 1)

@[simp] theorem arcIndex_zero : arcIndex i 0 = i + 1 := add_zero _

@[simp] theorem arcIndex_last : arcIndex i (Fin.last n) = i := by
  change i + 1 + Fin.last n = i
  rw [add_right_comm, add_assoc, Fin.last_add_one, add_zero]

def arcSide (k : Fin n) : Fin (n + 1) := arcIndex i k.castSucc

theorem arcIndex_succ (k : Fin n) : arcIndex i k.succ = arcSide i k + 1 := by
  change i + 1 + k.succ = i + 1 + k.castSucc + 1
  rw [add_assoc (i + 1), Fin.coeSucc_eq_succ]

theorem arcSide_ne (k : Fin n) : arcSide i k ≠ i :=
  fun h => k.castSucc_ne_last ((arcIndex i).injective (h.trans (arcIndex_last i).symm))

theorem existsUnique_arcSide_iff (v : Fin (n + 1)) :
    (∃! k, arcSide i k = v) ↔ v ≠ i := by
  constructor
  · rintro ⟨k, rfl, _⟩
    exact arcSide_ne i k
  · intro h
    obtain ⟨t, rfl⟩ := (arcIndex i).surjective v
    rcases Fin.eq_castSucc_or_eq_last t with ⟨k, rfl⟩ | rfl
    · exact ⟨k, rfl, fun l hl => Fin.castSucc_injective _ ((arcIndex i).injective hl)⟩
    · exact (h (arcIndex_last i)).elim

end BoundaryRun

open BoundaryRun

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b) (i : C.Vertex) (x : ℝ)

def arcLift (t : C.Vertex) : ℝ :=
  x + Fin.partialSum (fun k => gap C.θ (arcSide i k)) t

@[simp] theorem arcLift_zero : C.arcLift i x 0 = x := by
  rw [arcLift, Fin.partialSum_zero, add_zero]

theorem arcLift_succ (k : Fin C.n) :
    C.arcLift i x k.succ = C.arcLift i x k.castSucc + gap C.θ (arcSide i k) := by
  rw [arcLift, Fin.partialSum_succ, arcLift, add_assoc]

theorem sum_gap_arcSide : ∑ k, gap C.θ (arcSide i k) = 2 * π - gap C.θ i := by
  have h := Equiv.sum_comp (arcIndex i) (gap C.θ)
  rw [Fin.sum_univ_castSucc, arcIndex_last, sum_gap] at h
  exact eq_sub_of_add_eq h

theorem arcLift_last :
    C.arcLift i x (Fin.last C.n) = x + (2 * π - gap C.θ i) := by
  rw [arcLift, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    Fin.sum_ofFn, C.sum_gap_arcSide]

theorem circleMap_arcLift {x : ℝ} (hx : circleMap C.center C.radius x = C.vertex (i + 1))
    (t : C.Vertex) :
    circleMap C.center C.radius (C.arcLift i x t) = C.vertex (arcIndex i t) := by
  induction t using Fin.induction with
  | zero => rw [C.arcLift_zero, arcIndex_zero, hx]
  | succ k ih =>
    rw [C.arcLift_succ, arcIndex_succ, ← sub_left_inj (a := C.center), ← C.rotate_gap,
      arcSide, ← ih, circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul,
      one_mul, add_comm]

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)

def exitArc : (D.cell j.castSucc).Vertex → ℝ :=
  (D.cell j.castSucc).arcLift (D.cell j.castSucc).exit
    ((D.cell j.castSucc).θ ((D.cell j.castSucc).exit + 1))

def entryArc : (D.cell j.succ).Vertex → ℝ :=
  (D.cell j.succ).arcLift (D.cell j.succ).entry (D.exitArc j (Fin.last _))

theorem entryArc_zero : D.entryArc j 0 = D.exitArc j (Fin.last _) :=
  (D.cell j.succ).arcLift_zero _ _

theorem exitArc_span :
    D.exitArc j (Fin.last _) - D.exitArc j 0 = 2 * π - 2 * D.exitAngle j := by
  rw [exitArc, AuxiliaryCell.arcLift_last, AuxiliaryCell.arcLift_zero, add_sub_cancel_left,
    exitAngle, oppositeAngle, mul_div_cancel₀ _ two_ne_zero]

theorem entryArc_span :
    D.entryArc j (Fin.last _) - D.entryArc j 0 = 2 * π - 2 * D.entryAngle j := by
  rw [entryArc, AuxiliaryCell.arcLift_last, AuxiliaryCell.arcLift_zero, add_sub_cancel_left,
    entryAngle, oppositeAngle, mul_div_cancel₀ _ two_ne_zero]

theorem entryArc_last_eq_iff :
    D.entryArc j (Fin.last _) = D.exitArc j 0 + 2 * π ↔ D.exitAngle j + D.entryAngle j = π := by
  have he := D.exitArc_span j
  have hi := D.entryArc_span j
  rw [D.entryArc_zero] at hi
  constructor <;> intro h <;> linarith only [he, hi, h]

theorem circleMap_exitArc (t : (D.cell j.castSucc).Vertex) :
    circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.exitArc j t) =
      (D.cell j.castSucc).vertex (arcIndex (D.cell j.castSucc).exit t) :=
  (D.cell j.castSucc).circleMap_arcLift _ rfl t

theorem circleMap_exitArc_endpoints :
    circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.exitArc j 0) =
        (D.separator j).U ∧
    circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.exitArc j (Fin.last _)) =
        (D.separator j).L := by
  rw [D.circleMap_exitArc, D.circleMap_exitArc, arcIndex_zero, arcIndex_last]
  exact (D.exit_endpoints j).symm

theorem circleMap_entryArc_of_tie (h : D.exitAngle j + D.entryAngle j = π)
    (t : (D.cell j.succ).Vertex) :
    circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.entryArc j t) =
      (D.cell j.succ).vertex (arcIndex (D.cell j.succ).entry t) := by
  obtain ⟨hc, hr⟩ := D.same_circle_of_tie j h
  rw [hc, hr, entryArc]
  apply (D.cell j.succ).circleMap_arcLift
  rw [← hc, ← hr, (D.circleMap_exitArc_endpoints j).2, (D.entry_endpoints j).2]

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
