module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedDevelopment

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open BoundaryRun

variable {M B n : ℕ} {r₀ : ℝ}

theorem BoundaryRun.steps_le_of_step {m : ℕ} [NeZero m] (f : Fin m → Fin (n + 1))
    (hf : ∀ x, f (x + 1) = f x ∨ f (x + 1) = f x + 1) (a b : Fin m) :
    steps (f a) (f b) ≤ (b - a).val := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    change steps (f a) (f b) ≤ steps a b
    induction h : steps a b generalizing a with
    | zero =>
      rw [(steps_eq_zero_iff _ _).mp h, (steps_eq_zero_iff _ _).mpr rfl]
    | succ t ih =>
      have hab : a ≠ b := by
        intro he
        rw [(steps_eq_zero_iff _ _).mpr he] at h
        exact Nat.succ_ne_zero _ h.symm
      have htail := ih (a + 1) (Nat.succ.inj ((steps_skip_first hab).trans h))
      by_cases he : f a = f b
      · rw [(steps_eq_zero_iff _ _).mpr he]
        exact Nat.zero_le _
      rcases hf a with hs | hs
      · rw [hs] at htail
        exact Nat.le_succ_of_le htail
      · rw [hs] at htail
        rw [← steps_skip_first he]
        exact Nat.succ_le_succ htail

namespace AuxiliaryDevelopment

variable (A : AuxiliaryDevelopment n)

private theorem steps_from_incidence {m : ℕ} {x y : Fin (m + 1)} (hxy : x ≠ y)
    {d : Option Separator} {p : Prop} [Decidable p] (hd : d = none ↔ p) :
    steps x y = steps (d.elim x (fun _ => x + 1)) y + (if p then 0 else 1) := by
  cases d with
  | none => rw [ite_eq_left (hd.mp rfl), Option.elim_none, add_zero]
  | some _ =>
    rw [ite_eq_right (hd.not.mp (Option.some_ne_none _)), Option.elim_some]
    exact (steps_skip_first hxy).symm

theorem steps_entry_exit (i : Fin (n + 1)) :
    steps (A.cell i).entry (A.cell i).exit =
      A.boundary.lowerSteps i + (if i = 0 then 0 else 1) :=
  steps_from_incidence (A.cell i).entry_ne_exit (A.entry_none_iff i)

theorem steps_exit_entry (i : Fin (n + 1)) :
    steps (A.cell i).exit (A.cell i).entry =
      A.boundary.upperSteps i + (if i = Fin.last n then 0 else 1) :=
  steps_from_incidence (A.cell i).entry_ne_exit.symm (A.exit_none_iff i)

end AuxiliaryDevelopment

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

@[simp] theorem survivingCell_eq_zero_iff (a : Fin (D.blockCount + 1)) :
    D.survivingCell a = 0 ↔ a = 0 := by
  rw [← D.survivingCell_zero, D.survivingCell.injective.eq_iff]

@[simp] theorem survivingCell_eq_last_iff (a : Fin (D.blockCount + 1)) :
    D.survivingCell a = Fin.last n ↔ a = Fin.last _ := by
  rw [← D.survivingCell_last, D.survivingCell.injective.eq_iff]

theorem steps_cellIndex (t : ℕ) (k : Fin (n + 1)) (x y : D.boundary.CellVertex k) :
    steps (D.cellIndex t k x) (D.cellIndex t k y) = (y - x).val := by
  simp only [steps, Fin.val_sub, Fin.coe_orderIso_apply, D.cellSize_eq t k]

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

theorem steps_contractIndex_le (k : Fin (n + 1)) (x y : D.boundary.CellVertex k) :
    steps (C.contractIndex k x) (C.contractIndex k y) ≤ (y - x).val := by
  refine steps_le_of_step (C.contractIndex k) (fun z => ?_) x y
  rcases (C.gap_mem k z).1.eq_or_lt with hz | hz
  · exact .inl ((C.contractIndex_eq_succ_iff k z).mpr hz.symm).symm
  · exact .inr (C.contractIndex_add_one_of_pos k hz)

theorem contractedDevelopment_lowerSteps_le (a : Fin (D.blockCount + 1)) :
    C.contractedDevelopment.boundary.lowerSteps a ≤ D.boundary.lowerSteps (D.survivingCell a) := by
  have h := C.steps_contractIndex_le (D.survivingCell a) (C.entry _) (C.exit _)
  change steps (C.contractedDevelopment.cell a).entry (C.contractedDevelopment.cell a).exit ≤ _ at h
  rw [← D.steps_cellIndex 0, C.index_entry, C.index_exit, C.contractedDevelopment.steps_entry_exit,
    (D.test 0).toAuxiliaryDevelopment.steps_entry_exit, D.fixed 0] at h
  simpa only [D.survivingCell_eq_zero_iff, Nat.add_le_add_iff_right] using h

theorem contractedDevelopment_upperSteps_le (a : Fin (D.blockCount + 1)) :
    C.contractedDevelopment.boundary.upperSteps a ≤ D.boundary.upperSteps (D.survivingCell a) := by
  have h := C.steps_contractIndex_le (D.survivingCell a) (C.exit _) (C.entry _)
  change steps (C.contractedDevelopment.cell a).exit (C.contractedDevelopment.cell a).entry ≤ _ at h
  rw [← D.steps_cellIndex 0, C.index_exit, C.index_entry, C.contractedDevelopment.steps_exit_entry,
    (D.test 0).toAuxiliaryDevelopment.steps_exit_entry, D.fixed 0] at h
  simpa only [D.survivingCell_eq_last_iff, Nat.add_le_add_iff_right] using h

theorem contractedDevelopment_charge_add_le (m : ℕ) :
    C.contractedDevelopment.boundary.charge m + 6 * m * (n - D.blockCount) ≤ D.boundary.charge m :=
  D.boundary.charge_add_le_of_contraction C.contractedDevelopment.boundary m
    D.survivingCell.toEmbedding C.contractedDevelopment_lowerSteps_le
    C.contractedDevelopment_upperSteps_le

theorem contractedDevelopment_charge_add_le_leastBudget :
    C.contractedDevelopment.boundary.charge M + 6 * M * (n - D.blockCount) ≤ leastBudget M B :=
  (C.contractedDevelopment_charge_add_le M).trans_eq D.charge_eq

theorem contractedDevelopment_charge_le :
    C.contractedDevelopment.boundary.charge M ≤ leastBudget M B :=
  (Nat.le_add_right _ _).trans C.contractedDevelopment_charge_add_le_leastBudget

end CellLimits

end DelaunayDirect.SaturatedPrice
