module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunChords
import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryHinges
import DelaunayDirect.UpperDirect.TerminalCyclicExtrema
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryCell

open Real Set TerminalRefinement

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def entryGap : ℝ := a.elim 0 (fun _ => gap C.θ C.entry)

def exitGap : ℝ := b.elim 0 (fun _ => gap C.θ C.exit)

theorem entryGap_nonneg : 0 ≤ C.entryGap := by
  cases a
  · exact le_rfl
  · exact (C.ordered.gap_mem C.entry).1.le

theorem exitGap_nonneg : 0 ≤ C.exitGap := by
  cases b
  · exact le_rfl
  · exact (C.ordered.gap_mem C.exit).1.le

@[simp] theorem entryGap_eq_zero_iff : C.entryGap = 0 ↔ a = none := by
  cases a
  · exact iff_of_true rfl rfl
  · exact iff_of_false (C.ordered.gap_mem C.entry).1.ne' (by simp)

@[simp] theorem exitGap_eq_zero_iff : C.exitGap = 0 ↔ b = none := by
  cases b
  · exact iff_of_true rfl rfl
  · exact iff_of_false (C.ordered.gap_mem C.exit).1.ne' (by simp)

theorem sum_sides {α : Type*} [AddCommMonoid α] (w : C.Vertex → α) :
    (∑ x : Fin C.lowerSteps, w (C.lower x.castSucc)) +
      (∑ y : Fin C.upperSteps, w (C.upper y.succ)) +
      (a.elim 0 (fun _ => w C.entry) + b.elim 0 (fun _ => w C.exit)) = ∑ k, w k := by
  let e : C.Step ↪ C.Vertex := ⟨C.sideStart, C.sideStart_injective⟩
  have hc : (Finset.univ.map e)ᶜ =
      a.elim ∅ (fun _ => {C.entry}) ∪ b.elim ∅ (fun _ => {C.exit}) := by
    ext k
    have hk : k ∈ Finset.univ.map e ↔ k ∈ range C.sideStart := by
      simp [e, Set.mem_range]
    rw [Finset.mem_compl, hk, C.mem_range_sideStart]
    cases a <;> cases b <;> simp
    exact or_iff_not_imp_left.symm
  have hs : (∑ k ∈ (Finset.univ.map e)ᶜ, w k) =
      a.elim 0 (fun _ => w C.entry) + b.elim 0 (fun _ => w C.exit) := by
    rw [hc]
    cases a <;> cases b <;> simp [C.entry_ne_exit]
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e) w, hs, Finset.sum_map,
    Fintype.sum_sum_type]
  rfl

theorem runGaps_total :
    (∑ x, C.lowerGap x) + C.exitGap + (∑ y, C.upperGap y) + C.entryGap = 2 * π := by
  rw [← sum_gap C.θ, ← C.sum_sides]
  unfold lowerGap upperGap entryGap exitGap
  ac_rfl

private theorem sum_mem_Ico {n : ℕ} {g : Fin n → ℝ}
    (h : 0 < n → (∑ i, g i) ∈ Ioo 0 (2 * π)) :
    (∑ i, g i) ∈ Ico 0 (2 * π) := by
  cases n with
  | zero => simpa using mul_pos two_pos pi_pos
  | succ n => exact Ioo_subset_Ico_self (h n.succ_pos)

theorem sum_lowerGap_mem_Ico : (∑ x, C.lowerGap x) ∈ Ico 0 (2 * π) :=
  sum_mem_Ico C.sum_lowerGap_mem

theorem sum_upperGap_mem_Ico : (∑ y, C.upperGap y) ∈ Ico 0 (2 * π) :=
  sum_mem_Ico C.sum_upperGap_mem

def lowerLift (t : ℝ) (i : Fin (C.lowerSteps + 1)) : ℝ :=
  t + Fin.partialSum C.lowerGap i

def upperLift (t : ℝ) (j : Fin (C.upperSteps + 1)) : ℝ :=
  t - Fin.partialSum C.upperGap j

@[simp] theorem lowerLift_zero (t : ℝ) : C.lowerLift t 0 = t := by
  rw [lowerLift, Fin.partialSum_zero, add_zero]

@[simp] theorem upperLift_zero (t : ℝ) : C.upperLift t 0 = t := by
  rw [upperLift, Fin.partialSum_zero, sub_zero]

theorem lowerLift_succ (t : ℝ) (x : Fin C.lowerSteps) :
    C.lowerLift t x.succ = C.lowerLift t x.castSucc + C.lowerGap x := by
  rw [lowerLift, Fin.partialSum_succ, lowerLift, add_assoc]

theorem upperLift_succ (t : ℝ) (y : Fin C.upperSteps) :
    C.upperLift t y.succ = C.upperLift t y.castSucc - C.upperGap y := by
  rw [upperLift, Fin.partialSum_succ, upperLift, sub_sub]

theorem lowerLift_last (t : ℝ) :
    C.lowerLift t (Fin.last _) = t + ∑ x, C.lowerGap x := by
  rw [lowerLift, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn]

theorem upperLift_last (t : ℝ) :
    C.upperLift t (Fin.last _) = t - ∑ y, C.upperGap y := by
  rw [upperLift, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn]

variable {t : ℝ}

theorem circleMap_lowerStart :
    circleMap C.center C.radius (C.θ C.lowerStart) = a.elim 0 Separator.L := by
  rw [← C.lowerPoint_zero, lowerPoint, C.lower_zero, vertex]

theorem circleMap_upperStart :
    circleMap C.center C.radius (C.θ C.entry) = a.elim 0 Separator.U := by
  rw [← C.upperPoint_zero, upperPoint, C.upper_zero, vertex]

theorem circleMap_lowerLift (ht : circleMap C.center C.radius t = a.elim 0 Separator.L)
    (i : Fin (C.lowerSteps + 1)) :
    circleMap C.center C.radius (C.lowerLift t i) = C.lowerPoint i := by
  induction i using Fin.induction with
  | zero => rw [C.lowerLift_zero, ht, C.lowerPoint_zero]
  | succ x ih =>
    unfold lowerPoint at ih ⊢
    rw [C.lowerLift_succ, C.lower_step, ← sub_left_inj (a := C.center), ← C.rotate_gap,
      ← ih, circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul, one_mul, add_comm]
    rfl

private theorem circleMap_sub_gap (k : C.Vertex)
    (ht : circleMap C.center C.radius t = C.vertex (k + 1)) :
    circleMap C.center C.radius (t - gap C.θ k) = C.vertex k := by
  rw [← sub_left_inj (a := C.center), ← C.rotate_complement_gap k, ← ht,
    circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul, one_mul,
    sub_add_eq_add_sub, add_comm (2 * π), add_sub_right_comm, periodic_circleMap]

theorem circleMap_upperLift (ht : circleMap C.center C.radius t = a.elim 0 Separator.U)
    (j : Fin (C.upperSteps + 1)) :
    circleMap C.center C.radius (C.upperLift t j) = C.upperPoint j := by
  induction j using Fin.induction with
  | zero => rw [C.upperLift_zero, ht, C.upperPoint_zero]
  | succ y ih =>
    rw [C.upperLift_succ]
    apply C.circleMap_sub_gap (C.upper y.succ)
    rw [C.upper_step]
    exact ih

theorem circleMap_lowerExit (ht : circleMap C.center C.radius t = a.elim 0 Separator.L) :
    circleMap C.center C.radius (t + ∑ x, C.lowerGap x) = b.elim 1 Separator.L := by
  rw [← C.lowerLift_last, C.circleMap_lowerLift ht, C.lowerPoint_last]

theorem circleMap_upperExit (ht : circleMap C.center C.radius t = a.elim 0 Separator.U) :
    circleMap C.center C.radius (t - ∑ y, C.upperGap y) = b.elim 1 Separator.U := by
  rw [← C.upperLift_last, C.circleMap_upperLift ht, C.upperPoint_last]

theorem circleMap_upperEntry (ht : circleMap C.center C.radius t = a.elim 0 Separator.L) :
    circleMap C.center C.radius (t + 2 * π - C.entryGap) = a.elim 0 Separator.U := by
  rw [← C.lowerPoint_zero, lowerPoint, C.lower_zero] at ht
  rw [← C.circleMap_upperStart]
  cases a with
  | none =>
    rw [entryGap, Option.elim_none, sub_zero, periodic_circleMap]
    exact ht
  | some d =>
    rw [add_sub_right_comm, periodic_circleMap]
    exact C.circleMap_sub_gap C.entry ht

private theorem abs_sub_lt_turn {g h : ℝ} (hg : g ∈ Ico 0 (2 * π)) (hh : h ∈ Ico 0 (2 * π)) :
    |g - h| < 2 * π :=
  abs_sub_lt_iff.mpr ⟨(sub_le_self _ hh.1).trans_lt hg.2, (sub_le_self _ hg.1).trans_lt hh.2⟩

theorem circleMap_add_eq_lowerExit_iff (ht : circleMap C.center C.radius t = a.elim 0 Separator.L)
    {g : ℝ} (hg : g ∈ Ico 0 (2 * π)) :
    circleMap C.center C.radius (t + g) = b.elim 1 Separator.L ↔ g = ∑ x, C.lowerGap x := by
  rw [← C.circleMap_lowerExit ht]
  refine ⟨fun h => add_left_cancel (eq_of_circleMap_eq C.radius_pos.ne' ?_ h), fun h => by rw [h]⟩
  rw [add_sub_add_left_eq_sub]
  exact abs_sub_lt_turn hg C.sum_lowerGap_mem_Ico

theorem circleMap_sub_eq_upperExit_iff (ht : circleMap C.center C.radius t = a.elim 0 Separator.U)
    {g : ℝ} (hg : g ∈ Ico 0 (2 * π)) :
    circleMap C.center C.radius (t - g) = b.elim 1 Separator.U ↔ g = ∑ y, C.upperGap y := by
  rw [← C.circleMap_upperExit ht]
  refine ⟨fun h => sub_right_inj.mp (eq_of_circleMap_eq C.radius_pos.ne' ?_ h), fun h => by rw [h]⟩
  rw [sub_sub_sub_cancel_left]
  exact abs_sub_lt_turn C.sum_upperGap_mem_Ico hg

@[simp] theorem sum_lowerGap_eq_zero_iff : (∑ x, C.lowerGap x) = 0 ↔ C.lowerSteps = 0 := by
  rw [eq_comm, ← C.circleMap_add_eq_lowerExit_iff C.circleMap_lowerStart
    (left_mem_Ico.mpr (mul_pos two_pos pi_pos)), add_zero, C.circleMap_lowerStart,
    C.lowerSteps_eq_zero_iff]

@[simp] theorem sum_upperGap_eq_zero_iff : (∑ y, C.upperGap y) = 0 ↔ C.upperSteps = 0 := by
  rw [eq_comm, ← C.circleMap_sub_eq_upperExit_iff C.circleMap_upperStart
    (left_mem_Ico.mpr (mul_pos two_pos pi_pos)), sub_zero, C.circleMap_upperStart,
    C.upperSteps_eq_zero_iff]

end DelaunayDirect.SaturatedPrice.AuxiliaryCell
