module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryCell
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryBoundaryEdges
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set RunGluing

structure AuxiliaryDevelopment (n : ℕ) where
  d : Fin (n + 2) → Option Separator
  none_iff : ∀ a, d a = none ↔ a = 0 ∨ a = Fin.last _
  cell : ∀ i : Fin (n + 1), AuxiliaryCell (d i.castSucc) (d i.succ)

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n)

@[simp] theorem d_zero : D.d 0 = none := (D.none_iff _).mpr (.inl rfl)

@[simp] theorem d_last : D.d (Fin.last _) = none := (D.none_iff _).mpr (.inr rfl)

theorem entry_none_iff (i : Fin (n + 1)) : D.d i.castSucc = none ↔ i = 0 := by
  rw [D.none_iff, or_iff_left i.castSucc_ne_last, ← Fin.castSucc_zero (n := n + 1),
    Fin.castSucc_inj]

theorem exit_none_iff (i : Fin (n + 1)) : D.d i.succ = none ↔ i = Fin.last _ :=
  (D.none_iff _).trans ((or_iff_right i.succ_ne_zero).trans Fin.succ_eq_last_succ)

def separator (j : Fin n) : Separator :=
  (D.d j.castSucc.succ).get (Option.ne_none_iff_isSome.mp
    ((D.exit_none_iff _).not.mpr j.castSucc_ne_last))

theorem d_internal (j : Fin n) : D.d j.castSucc.succ = some (D.separator j) :=
  (Option.some_get _).symm

section

variable {α : Type*} [Zero α] [One α] (f : Separator → α)

def atCut (a : Fin (n + 2)) : α := (D.d a).elim (if a = 0 then 0 else 1) f

@[simp] theorem atCut_zero : D.atCut f 0 = 0 := by simp [atCut]

@[simp] theorem atCut_last : D.atCut f (Fin.last _) = 1 := by
  simp [atCut, Fin.last_pos.ne']

theorem atCut_internal (j : Fin n) : D.atCut f j.castSucc.succ = f (D.separator j) := by
  rw [atCut, D.d_internal, Option.elim_some]

theorem atCut_castSucc (i : Fin (n + 1)) :
    D.atCut f i.castSucc = (D.d i.castSucc).elim 0 f := by
  rw [atCut]
  cases h : D.d i.castSucc with
  | none => rw [ite_eq_left (((D.none_iff _).mp h).resolve_right i.castSucc_ne_last)]
  | some => rfl

theorem atCut_succ (i : Fin (n + 1)) : D.atCut f i.succ = (D.d i.succ).elim 1 f := by
  rw [atCut, ite_eq_right i.succ_ne_zero]

end

def mark : Fin (n + 2) → ℝ := D.atCut Separator.u

@[simp] theorem mark_zero : D.mark 0 = 0 := D.atCut_zero _

@[simp] theorem mark_last : D.mark (Fin.last _) = 1 := D.atCut_last _

theorem mark_internal (j : Fin n) : D.mark j.castSucc.succ = (D.separator j).u :=
  D.atCut_internal _ j

theorem mark_lt (i : Fin (n + 1)) : D.mark i.castSucc < D.mark i.succ := by
  rw [mark, D.atCut_castSucc, D.atCut_succ]
  exact (D.cell i).lt

theorem strictMono_mark : StrictMono D.mark := Fin.strictMono_iff_lt_succ.mpr D.mark_lt

theorem mark_mem (a : Fin (n + 2)) : D.mark a ∈ Icc (0 : ℝ) 1 :=
  ⟨D.mark_zero.symm.trans_le (D.strictMono_mark.monotone (Fin.zero_le a)),
    (D.strictMono_mark.monotone a.le_last).trans_eq D.mark_last⟩

theorem strictMono_separator_u : StrictMono fun j => (D.separator j).u := by
  intro i j h
  change (D.separator i).u < (D.separator j).u
  rw [← D.mark_internal, ← D.mark_internal]
  exact D.strictMono_mark (Fin.succ_lt_succ_iff.mpr h)

theorem segment_subset (i : Fin (n + 1)) :
    segment ℝ (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) ⊆ (D.cell i).hull := by
  rw [mark, D.atCut_castSucc, D.atCut_succ]
  exact (D.cell i).segment_subset

theorem mapsTo_Icc (i : Fin (n + 1)) :
    MapsTo Complex.ofReal (Icc (D.mark i.castSucc) (D.mark i.succ)) (D.cell i).hull := by
  rw [mapsTo_iff_image_subset, ofReal_image_Icc_eq_segment (D.mark_lt i).le]
  exact D.segment_subset i

theorem iUnion_pieces :
    (⋃ i : Fin (n + 1), Icc (D.mark i.castSucc) (D.mark i.succ)) = Icc 0 1 := by
  let I (i : Fin (n + 1)) := Icc (D.mark i.castSucc) (D.mark i.succ)
  refine subset_antisymm (iUnion_subset fun i =>
    Icc_subset_Icc (D.mark_mem _).1 (D.mark_mem _).2) ?_
  suffices ∀ a, Icc (D.mark 0) (D.mark a) ⊆ ⋃ i, I i by
    simpa only [D.mark_zero, D.mark_last] using this (Fin.last _)
  intro a
  induction a using Fin.induction with
  | zero => exact (Icc_subset_Icc_right (D.mark_lt 0).le).trans (subset_iUnion I 0)
  | succ i ih => exact Icc_subset_Icc_union_Icc.trans (union_subset ih (subset_iUnion I i))

theorem piece_length (i : Fin (n + 1)) :
    dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) = D.mark i.succ - D.mark i.castSucc := by
  rw [Complex.isometry_ofReal.dist_eq, dist_comm, Real.dist_eq,
    abs_of_pos (sub_pos.mpr (D.mark_lt i))]

theorem sum_lengths :
    ∑ i : Fin (n + 1), dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) = 1 := by
  have hall : Finset.Iic (Fin.last n) = Finset.univ :=
    Finset.eq_univ_of_forall fun i => Finset.mem_Iic.mpr i.le_last
  simp only [D.piece_length]
  simpa only [hall, Fin.succ_last, D.mark_last, D.mark_zero, sub_zero] using
    Fin.sum_Iic_sub (Fin.last n) D.mark

abbrev boundary : BoundaryLists n where
  lowerSteps i := (D.cell i).lowerSteps
  upperSteps i := (D.cell i).upperSteps
  first := (D.cell 0).terminal_steps_pos (.inl D.d_zero)
  last := (D.cell (Fin.last n)).terminal_steps_pos (.inr D.d_last)
  advance i := (D.cell i).advance

theorem singleton_size (D : AuxiliaryDevelopment 0) :
    D.boundary.L + D.boundary.U = (D.cell 0).n + 1 := by
  rw [BoundaryLists.L, BoundaryLists.U, Fin.sum_univ_one, Fin.sum_univ_one]
  have h := (D.cell 0).steps_total
  have hc : AuxiliaryCell.separatorCount (D.d (0 : Fin 1).castSucc) (D.d (0 : Fin 1).succ) = 0 := by
    change AuxiliaryCell.separatorCount (D.d 0) (D.d (Fin.last _)) = 0
    rw [D.d_zero, D.d_last]
    rfl
  rw [hc, add_zero] at h
  exact h

theorem three_le_size : 3 ≤ D.boundary.L + D.boundary.U := by
  apply D.boundary.three_le_size
  rintro rfl
  rw [D.singleton_size]
  exact (D.cell 0).size

theorem lower_compatible :
    RunGluing.Compatible D.boundary.lowerSteps (fun i => (D.cell i).lowerPoint) := by
  intro i j h
  dsimp only
  rw [AuxiliaryCell.lowerPoint_last, AuxiliaryCell.lowerPoint_zero,
    ← D.atCut_succ, ← D.atCut_castSucc, h]

theorem upper_compatible :
    RunGluing.Compatible D.boundary.upperSteps (fun i => (D.cell i).upperPoint) := by
  intro i j h
  dsimp only
  rw [AuxiliaryCell.upperPoint_last, AuxiliaryCell.upperPoint_zero,
    ← D.atCut_succ, ← D.atCut_castSucc, h]

def Develops (p : D.boundary.Vertex → ℂ) : Prop :=
  (∀ i x, p (D.boundary.lower (index D.boundary.lowerSteps i x)) = (D.cell i).lowerPoint x) ∧
  (∀ i y, p (D.boundary.upper (index D.boundary.upperSteps i y)) = (D.cell i).upperPoint y)

theorem existsUnique_development : ∃! p, D.Develops p := by
  apply (D.boundary.compatible_runs_iff_existsUnique
    (fun i => (D.cell i).lowerPoint) (fun i => (D.cell i).upperPoint)).mp
  refine ⟨D.lower_compatible, D.upper_compatible, ?_, ?_⟩
  · rw [AuxiliaryCell.lowerPoint_zero, AuxiliaryCell.upperPoint_zero, Fin.castSucc_zero,
      D.d_zero, Option.elim_none, Option.elim_none]
  · rw [AuxiliaryCell.lowerPoint_last, AuxiliaryCell.upperPoint_last, Fin.succ_last,
      D.d_last, Option.elim_none, Option.elim_none]

def develop : D.boundary.Vertex → ℂ := D.existsUnique_development.exists.choose

theorem develops : D.Develops D.develop := D.existsUnique_development.exists.choose_spec

@[simp] theorem develop_lower (i : Fin (n + 1)) (x : Fin ((D.cell i).lowerSteps + 1)) :
    D.develop (D.boundary.lower (index D.boundary.lowerSteps i x)) = (D.cell i).lowerPoint x :=
  D.develops.1 i x

@[simp] theorem develop_upper (i : Fin (n + 1)) (y : Fin ((D.cell i).upperSteps + 1)) :
    D.develop (D.boundary.upper (index D.boundary.upperSteps i y)) = (D.cell i).upperPoint y :=
  D.develops.2 i y

@[simp] theorem develop_source : D.develop D.boundary.source = 0 := by
  have h := (D.develop_lower 0 0).trans (D.cell 0).lowerPoint_zero
  simpa only [index_zero, Fin.castSucc_zero, cut_zero, BoundaryLists.lower_zero,
    D.d_zero, Option.elim_none] using h

theorem develop_lowerCut (a : Fin (n + 2)) :
    D.develop (D.boundary.lowerCut a) = D.atCut Separator.L a := by
  cases a using Fin.cases with
  | zero => simp
  | succ i =>
    rw [BoundaryLists.lowerCut, ← index_last, D.develop_lower, AuxiliaryCell.lowerPoint_last,
      D.atCut_succ]

theorem develop_upperCut (a : Fin (n + 2)) :
    D.develop (D.boundary.upperCut a) = D.atCut Separator.U a := by
  cases a using Fin.cases with
  | zero => simp
  | succ i =>
    rw [BoundaryLists.upperCut, ← index_last, D.develop_upper, AuxiliaryCell.upperPoint_last,
      D.atCut_succ]

@[simp] theorem develop_target : D.develop D.boundary.target = 1 := by
  rw [← D.boundary.upperCut_last, D.develop_upperCut, D.atCut_last]

@[simp] theorem develop_joinLower (j : Fin n) :
    D.develop (D.boundary.joinLower j) = (D.separator j).L := by
  rw [BoundaryLists.joinLower, D.develop_lowerCut, D.atCut_internal]

@[simp] theorem develop_joinUpper (j : Fin n) :
    D.develop (D.boundary.joinUpper j) = (D.separator j).U := by
  rw [BoundaryLists.joinUpper, D.develop_upperCut, D.atCut_internal]

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
