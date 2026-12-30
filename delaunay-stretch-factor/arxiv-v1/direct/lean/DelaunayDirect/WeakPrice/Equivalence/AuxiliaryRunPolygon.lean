module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunArcs
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedPolygon
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryCell

open Real TerminalRefinement BoundaryRun
open scoped Fin.NatCast

variable {a b : Option Separator}

structure RunSubdivision (C : AuxiliaryCell a b) where
  l : ℕ
  u : ℕ
  lowerGap : Fin l → ℝ
  upperGap : Fin u → ℝ
  lower_pos : ∀ x, 0 < lowerGap x
  upper_pos : ∀ y, 0 < upperGap y
  lower_sum : ∑ x, lowerGap x = ∑ x, C.lowerGap x
  upper_sum : ∑ y, upperGap y = ∑ y, C.upperGap y
  size : 3 ≤ l + u + separatorCount a b

namespace RunSubdivision

variable {C : AuxiliaryCell a b} (P : C.RunSubdivision)

def n : ℕ := P.l + P.u + separatorCount a b - 1

theorem n_add_one : P.n + 1 = P.l + b.isSome.toNat + P.u + a.isSome.toNat := by
  have := P.size
  unfold n separatorCount at *
  omega

theorem three_le_size : 3 ≤ P.n + 1 := by
  have := P.size
  unfold n
  omega

abbrev Vertex := Fin (P.n + 1)

abbrev Step := ((Fin P.l ⊕ Fin b.isSome.toNat) ⊕ Fin P.u) ⊕ Fin a.isSome.toNat

def sideStart : P.Step ≃ P.Vertex :=
  ((Equiv.sumCongr ((Equiv.sumCongr finSumFinEquiv Fin.revPerm).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr P.n_add_one.symm)

def stepGap : P.Step → ℝ :=
  Sum.elim (Sum.elim (Sum.elim P.lowerGap (fun _ => C.exitGap)) P.upperGap)
    (fun _ => C.entryGap)

def gaps (k : P.Vertex) : ℝ := P.stepGap (P.sideStart.symm k)

@[simp] theorem gaps_sideStart (s : P.Step) : P.gaps (P.sideStart s) = P.stepGap s := by
  rw [gaps, Equiv.symm_apply_apply]

theorem gaps_pos (k : P.Vertex) : 0 < P.gaps k := by
  obtain ⟨s, rfl⟩ := P.sideStart.surjective k
  rw [P.gaps_sideStart]
  rcases s with ((x | i) | y) | j
  · exact P.lower_pos x
  · cases b with
    | none => exact Fin.elim0 i
    | some _ => exact (C.ordered.gap_mem C.exit).1
  · exact P.upper_pos y
  · cases a with
    | none => exact Fin.elim0 j
    | some _ => exact (C.ordered.gap_mem C.entry).1

theorem sum_gaps : ∑ k, P.gaps k = 2 * π := by
  rw [← Equiv.sum_comp P.sideStart P.gaps]
  simp only [P.gaps_sideStart, Fintype.sum_sum_type, stepGap, Sum.elim_inl, Sum.elim_inr,
    P.lower_sum, P.upper_sum]
  have he : ∑ _ : Fin a.isSome.toNat, C.entryGap = C.entryGap := by
    cases a <;> simp [entryGap]
  have hf : ∑ _ : Fin b.isSome.toNat, C.exitGap = C.exitGap := by
    cases b <;> simp [exitGap]
  rw [he, hf, C.runGaps_total]

def θ : P.Vertex → ℝ := anglesOfGaps (C.θ C.lowerStart) P.gaps

theorem ordered : Ordered P.θ :=
  anglesOfGaps_ordered _ _ P.gaps_pos P.sum_gaps

@[simp] theorem θ_zero : P.θ 0 = C.θ C.lowerStart := anglesOfGaps_zero _ _

theorem gap_θ (k : P.Vertex) : gap P.θ k = P.gaps k :=
  gap_anglesOfGaps _ _ P.sum_gaps k

def lower (x : Fin (P.l + 1)) : P.Vertex := x.val

def upperOffset (y : Fin (P.u + 1)) : ℕ := P.l + b.isSome.toNat + y.rev.val

def upper (y : Fin (P.u + 1)) : P.Vertex := P.upperOffset y

def entry : P.Vertex := P.upper 0

def exit : P.Vertex := P.lower (Fin.last _)

theorem upperOffset_step (y : Fin P.u) :
    P.upperOffset y.succ + 1 = P.upperOffset y.castSucc := by
  simp only [upperOffset, Fin.rev_succ, Fin.rev_castSucc, Fin.val_succ, Fin.val_castSucc,
    Nat.add_assoc]

theorem upperOffset_succ_lt (y : Fin P.u) : P.upperOffset y.succ < P.n + 1 := by
  rw [upperOffset, Fin.rev_succ, Fin.val_castSucc, P.n_add_one]
  have := y.rev.isLt
  omega

theorem upper_eq_sub (y : Fin (P.u + 1)) : P.upper y = P.entry - (y.val : P.Vertex) := by
  rw [eq_sub_iff_add_eq, entry, upper, upper, ← Nat.cast_add, upperOffset, upperOffset,
    Nat.add_assoc, Fin.rev_add_cast, Fin.rev_zero, Fin.val_last]

theorem sideStart_lower (x : Fin P.l) :
    P.sideStart (.inl (.inl (.inl x))) = P.lower x.castSucc :=
  (Fin.cast_val_eq_self (P.sideStart (.inl (.inl (.inl x))))).symm

theorem sideStart_upper (y : Fin P.u) :
    P.sideStart (.inl (.inr y)) = P.upper y.succ := by
  rw [upper, upperOffset, Fin.rev_succ]
  exact (Fin.cast_val_eq_self (P.sideStart (.inl (.inr y)))).symm

theorem gap_lower (x : Fin P.l) : gap P.θ (P.lower x.castSucc) = P.lowerGap x := by
  rw [P.gap_θ, ← P.sideStart_lower, P.gaps_sideStart]
  rfl

theorem gap_upper (y : Fin P.u) : gap P.θ (P.upper y.succ) = P.upperGap y := by
  rw [P.gap_θ, ← P.sideStart_upper, P.gaps_sideStart]
  rfl

theorem entry_eq_last (ha : a ≠ none) : P.entry = Fin.last _ := by
  have hs := P.n_add_one
  rw [Option.isSome_iff_ne_none.mpr ha, Bool.toNat_true] at hs
  rw [entry, upper, upperOffset, Fin.rev_zero, Fin.val_last, ← Nat.succ.inj hs]
  exact Fin.cast_val_eq_self (Fin.last _)

theorem entry_eq_zero (ha : a = none) : P.entry = 0 := by
  subst a
  have hs : P.n + 1 = P.l + b.isSome.toNat + P.u := P.n_add_one
  rw [entry, upper, upperOffset, Fin.rev_zero, Fin.val_last, ← hs, Fin.natCast_self]

theorem lowerStart_eq_zero : a.elim P.entry (fun _ => P.entry + 1) = 0 := by
  cases a with
  | none => exact P.entry_eq_zero rfl
  | some _ => rw [Option.elim_some, P.entry_eq_last (by simp), Fin.last_add_one]

theorem upper_last : P.upper (Fin.last _) = b.elim P.exit (fun _ => P.exit + 1) := by
  cases b <;> simp [upper, upperOffset, exit, lower]

private theorem separator_index {d : Option Separator} (i : Fin d.isSome.toNat) : i.val = 0 :=
  Nat.lt_one_iff.mp (i.isLt.trans_le (by cases d <;> simp))

theorem sideStart_entry (i : Fin a.isSome.toNat) : P.sideStart (.inr i) = P.entry := by
  rw [entry, upper, upperOffset, Fin.rev_zero, Fin.val_last]
  refine (Fin.cast_val_eq_self (P.sideStart (.inr i))).symm.trans ?_
  change (↑(P.l + b.isSome.toNat + P.u + i.val) : P.Vertex) = _
  rw [separator_index i, Nat.add_zero (P.l + b.isSome.toNat + P.u)]

theorem sideStart_exit (i : Fin b.isSome.toNat) :
    P.sideStart (.inl (.inl (.inr i))) = P.exit := by
  refine (Fin.cast_val_eq_self (P.sideStart (.inl (.inl (.inr i))))).symm.trans ?_
  change (↑(P.l + i.val) : P.Vertex) = _
  rw [separator_index i, Nat.add_zero P.l]
  rfl

theorem gap_entry (ha : a ≠ none) : gap P.θ P.entry = gap C.θ C.entry := by
  obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.mp ha
  rw [P.gap_θ, ← P.sideStart_entry (0 : Fin 1), P.gaps_sideStart]
  rfl

theorem gap_exit (hb : b ≠ none) : gap P.θ P.exit = gap C.θ C.exit := by
  obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.mp hb
  rw [P.gap_θ, ← P.sideStart_exit (0 : Fin 1), P.gaps_sideStart]
  rfl

private theorem sum_eq_zero_iff {m : ℕ} {f : Fin m → ℝ} (hp : ∀ i, 0 < f i) :
    (∑ i, f i) = 0 ↔ m = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    exact iff_of_false (Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty).ne' (by omega)

theorem lower_empty_iff : P.l = 0 ↔ C.lowerSteps = 0 := by
  rw [← sum_eq_zero_iff P.lower_pos, P.lower_sum, C.sum_lowerGap_eq_zero_iff]

theorem upper_empty_iff : P.u = 0 ↔ C.upperSteps = 0 := by
  rw [← sum_eq_zero_iff P.upper_pos, P.upper_sum, C.sum_upperGap_eq_zero_iff]

theorem counts_lt : P.l < P.n + 1 ∧ P.u < P.n + 1 := by
  rw [P.n_add_one]
  cases b with
  | some _ =>
    simp only [Option.isSome_some, Bool.toNat_true]
    omega
  | none =>
    obtain ⟨hl, hu⟩ := C.terminal_steps_pos (.inr rfl)
    have := mt P.lower_empty_iff.mp hl.ne'
    have := mt P.upper_empty_iff.mp hu.ne'
    omega

theorem steps_lower : steps 0 P.exit = P.l := by
  rw [steps, sub_zero, exit, lower, Fin.val_last, Fin.val_cast_of_lt P.counts_lt.1]

theorem steps_upper : steps (P.upper (Fin.last _)) P.entry = P.u := by
  rw [steps, P.upper_eq_sub, sub_sub_cancel, Fin.val_last, Fin.val_cast_of_lt P.counts_lt.2]

def lift (k : ℕ) : ℝ :=
  if k = P.n + 1 then C.θ C.lowerStart + 2 * π else P.θ k

theorem lift_step {k : ℕ} (hk : k < P.n + 1) :
    P.lift (k + 1) = P.lift k + gap P.θ (k : P.Vertex) := by
  have h : (k : P.Vertex) = Fin.last _ ↔ k + 1 = P.n + 1 := by
    rw [Fin.ext_iff, Fin.val_cast_of_lt hk, Fin.val_last, Nat.succ_inj]
  rw [lift, lift, ite_eq_right hk.ne, gap, add_sub_cancel, if_congr h rfl rfl,
    P.θ_zero, Nat.cast_add, Nat.cast_one]

theorem lift_lower (x : Fin (P.l + 1)) :
    P.lift x.val = C.θ C.lowerStart + Fin.partialSum P.lowerGap x := by
  induction x using Fin.induction with
  | zero => simp [lift]
  | succ x ih =>
    rw [Fin.val_succ, P.lift_step (x.isLt.trans P.counts_lt.1), Fin.partialSum_succ, ← add_assoc]
    exact congrArg₂ (· + ·) ih (P.gap_lower x)

theorem lift_upper_zero :
    P.lift (P.upperOffset 0) = C.θ C.lowerStart + 2 * π - C.entryGap := by
  have h : P.upperOffset 0 + a.isSome.toNat = P.n + 1 := by
    rw [upperOffset, Fin.rev_zero, Fin.val_last, P.n_add_one]
  cases a with
  | none =>
    change P.upperOffset 0 = P.n + 1 at h
    rw [h, lift, ite_eq_left rfl, entryGap, Option.elim_none, sub_zero]
  | some d =>
    change P.upperOffset 0 + 1 = P.n + 1 at h
    have hs := P.lift_step (show P.upperOffset 0 < P.n + 1 by omega)
    change P.lift (P.upperOffset 0 + 1) = P.lift (P.upperOffset 0) + gap P.θ P.entry at hs
    rw [h, P.gap_entry (by simp)] at hs
    exact eq_sub_of_add_eq (hs.symm.trans (ite_eq_left rfl))

theorem lift_upper (y : Fin (P.u + 1)) :
    P.lift (P.upperOffset y) =
      C.θ C.lowerStart + 2 * π - C.entryGap - Fin.partialSum P.upperGap y := by
  induction y using Fin.induction with
  | zero => rw [P.lift_upper_zero, Fin.partialSum_zero, sub_zero]
  | succ y ih =>
    have hs := P.lift_step (P.upperOffset_succ_lt y)
    rw [P.upperOffset_step, ih] at hs
    rw [Fin.partialSum_succ, ← sub_sub]
    exact eq_sub_of_add_eq ((congrArg (P.lift (P.upperOffset y.succ) + ·)
      (P.gap_upper y).symm).trans hs.symm)

def vertex (k : P.Vertex) : ℂ := circleMap C.center C.radius (P.θ k)

theorem vertex_cast (k : ℕ) : P.vertex k = circleMap C.center C.radius (P.lift k) := by
  rw [vertex, lift]
  split
  · subst k
    rw [Fin.natCast_self, P.θ_zero, periodic_circleMap]
  · rfl

theorem vertex_lower (x : Fin (P.l + 1)) :
    P.vertex (P.lower x) =
      circleMap C.center C.radius (C.θ C.lowerStart + Fin.partialSum P.lowerGap x) := by
  rw [lower, P.vertex_cast, P.lift_lower]

theorem vertex_upper (y : Fin (P.u + 1)) :
    P.vertex (P.upper y) = circleMap C.center C.radius
      (C.θ C.lowerStart + 2 * π - C.entryGap - Fin.partialSum P.upperGap y) := by
  rw [upper, P.vertex_cast, P.lift_upper]

theorem vertex_zero : P.vertex 0 = a.elim 0 Separator.L := by
  rw [vertex, P.θ_zero, C.circleMap_lowerStart]

theorem vertex_entry : P.vertex P.entry = a.elim 0 Separator.U := by
  rw [entry, P.vertex_upper, Fin.partialSum_zero, sub_zero]
  exact C.circleMap_upperEntry C.circleMap_lowerStart

theorem vertex_exit : P.vertex P.exit = b.elim 1 Separator.L := by
  rw [exit, P.vertex_lower, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    Fin.sum_ofFn, P.lower_sum]
  exact C.circleMap_lowerExit C.circleMap_lowerStart

theorem vertex_upper_last : P.vertex (P.upper (Fin.last _)) = b.elim 1 Separator.U := by
  rw [P.vertex_upper, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    Fin.sum_ofFn, P.upper_sum]
  exact C.circleMap_upperExit (C.circleMap_upperEntry C.circleMap_lowerStart)

end RunSubdivision

end DelaunayDirect.SaturatedPrice.AuxiliaryCell
