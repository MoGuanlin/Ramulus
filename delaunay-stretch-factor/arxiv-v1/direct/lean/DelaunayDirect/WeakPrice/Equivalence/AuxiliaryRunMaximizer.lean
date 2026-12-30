module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryMaximization
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryRunDevelopment
import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open TerminalRefinement BoundaryRun

def BoundaryRun.Spaced {k : ℕ} (M : ℕ) (α : Fin k → ℝ) : Prop :=
  0 < k → M ≤ k ∧ ∀ x, α x = (∑ y, α y) / k

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b) (M : ℕ)

def equalLowerSubdivision (h : 0 < C.lowerSteps) : C.RunSubdivision where
  l := max M C.lowerSteps
  u := C.upperSteps
  lowerGap := fun _ => (∑ x, C.lowerGap x) / ↑(max M C.lowerSteps)
  upperGap := C.upperGap
  lower_pos := fun _ => (equal_subdivision C.radius (C.sum_lowerGap_mem h).1
    (h.trans_le (le_max_right M _))).1
  upper_pos := C.upperGap_pos
  lower_sum := (equal_subdivision C.radius (C.sum_lowerGap_mem h).1
    (h.trans_le (le_max_right M _))).2.1
  upper_sum := rfl
  size := (C.size.trans_eq C.steps_total.symm).trans
    (add_le_add (add_le_add (le_max_right _ _) le_rfl) le_rfl)

def equalUpperSubdivision (h : 0 < C.upperSteps) : C.RunSubdivision where
  l := C.lowerSteps
  u := max M C.upperSteps
  lowerGap := C.lowerGap
  upperGap := fun _ => (∑ y, C.upperGap y) / ↑(max M C.upperSteps)
  lower_pos := C.lowerGap_pos
  upper_pos := fun _ => (equal_subdivision C.radius (C.sum_upperGap_mem h).1
    (h.trans_le (le_max_right M _))).1
  lower_sum := rfl
  upper_sum := (equal_subdivision C.radius (C.sum_upperGap_mem h).1
    (h.trans_le (le_max_right M _))).2.1
  size := (C.size.trans_eq C.steps_total.symm).trans
    (add_le_add (add_le_add le_rfl (le_max_right _ _)) le_rfl)

end AuxiliaryCell

namespace AuxiliaryTest

variable {n m : ℕ} (T : AuxiliaryTest n)

def RunSpacing (M : ℕ) : Prop :=
  ∀ i, Spaced M (T.cell i).lowerGap ∧ Spaced M (T.cell i).upperGap

variable (i : Fin (n + 1)) (M : ℕ)

theorem equalLower_competitor (h : 0 < (T.cell i).lowerSteps) :
    let U := T.resubdivide i ((T.cell i).equalLowerSubdivision M h)
    U.boundary.charge M = T.boundary.charge M ∧ U.separatorSumSq = T.separatorSumSq ∧
      T.distance ≤ U.distance ∧ T.perimeter ≤ U.perimeter ∧
      (T.perimeter < U.perimeter ↔ ¬ Spaced M (T.cell i).lowerGap) := by
  let C := T.cell i
  let P := C.equalLowerSubdivision M h
  have hl : (∑ x, chord C.radius (P.lowerGap x)) =
      maxChordSum C.radius (∑ x, C.lowerGap x) (max M C.lowerSteps) :=
    (equal_subdivision C.radius (C.sum_lowerGap_mem h).1 (h.trans_le (le_max_right M _))).2.2
  have hu : (∑ y, chord C.radius (P.upperGap y)) = T.boundary.upperRunLength T.develop i :=
    (T.upperRunLength_eq_sum_chord i).symm
  have hs := T.lowerRunLength_reserved i h M
  dsimp only at hs ⊢
  refine ⟨T.resubdivide_charge i P ⟨le_max_right _ _, le_rfl⟩ ⟨le_rfl, le_max_right _ _⟩,
    T.resubdivide_separatorSumSq i P, T.distance_le_resubdivide i P (hs.1.trans_eq hl.symm) hu.ge,
    ?_⟩
  rw [← sub_nonneg, ← sub_pos, resubdivide_toAuxiliaryDevelopment,
    T.resubdivide_perimeter_sub i P, hu, sub_self, add_zero, hl, sub_nonneg, sub_pos,
    hs.1.lt_iff_ne, Ne, hs.2, Spaced, imp_iff_right h]
  exact ⟨hs.1, Iff.rfl⟩

theorem equalUpper_competitor (h : 0 < (T.cell i).upperSteps) :
    let U := T.resubdivide i ((T.cell i).equalUpperSubdivision M h)
    U.boundary.charge M = T.boundary.charge M ∧ U.separatorSumSq = T.separatorSumSq ∧
      T.distance ≤ U.distance ∧ T.perimeter ≤ U.perimeter ∧
      (T.perimeter < U.perimeter ↔ ¬ Spaced M (T.cell i).upperGap) := by
  let C := T.cell i
  let P := C.equalUpperSubdivision M h
  have hl : (∑ x, chord C.radius (P.lowerGap x)) = T.boundary.lowerRunLength T.develop i :=
    (T.lowerRunLength_eq_sum_chord i).symm
  have hu : (∑ y, chord C.radius (P.upperGap y)) =
      maxChordSum C.radius (∑ y, C.upperGap y) (max M C.upperSteps) :=
    (equal_subdivision C.radius (C.sum_upperGap_mem h).1 (h.trans_le (le_max_right M _))).2.2
  have hs := T.upperRunLength_reserved i h M
  dsimp only at hs ⊢
  refine ⟨T.resubdivide_charge i P ⟨le_rfl, le_max_right _ _⟩ ⟨le_max_right _ _, le_rfl⟩,
    T.resubdivide_separatorSumSq i P, T.distance_le_resubdivide i P hl.ge (hs.1.trans_eq hu.symm),
    ?_⟩
  rw [← sub_nonneg, ← sub_pos, resubdivide_toAuxiliaryDevelopment,
    T.resubdivide_perimeter_sub i P, hl, sub_self, zero_add, hu, sub_nonneg, sub_pos,
    hs.1.lt_iff_ne, Ne, hs.2, Spaced, imp_iff_right h]
  exact ⟨hs.1, Iff.rfl⟩

namespace Maximizes

variable {T M} {B : ℕ} {r₀ δ : ℝ} (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ)
include hT hδ

theorem perimeter_le_of_distance_le {U : AuxiliaryTest m}
    (hc : U.boundary.charge M ≤ T.boundary.charge M) (hQ : U.separatorSumSq = T.separatorSumSq)
    (hd : T.distance ≤ U.distance) : U.perimeter ≤ T.perimeter := by
  by_contra! hp
  apply (hT.objective_le_of_distance_le hc hd).not_gt
  rw [T.objective_eq, U.objective_eq, hQ]
  exact add_lt_add_left (add_lt_add_of_le_of_lt hd (mul_lt_mul_of_pos_left hp hδ)) _

theorem lowerRun_spaced (i : Fin (n + 1)) : Spaced M (T.cell i).lowerGap := by
  intro h
  obtain ⟨hc, hQ, hd, _, hp⟩ := T.equalLower_competitor i M h
  have hle := hT.perimeter_le_of_distance_le hδ hc.le hQ hd
  exact (not_not.mp (hp.not.mp hle.not_gt)) h

theorem upperRun_spaced (i : Fin (n + 1)) : Spaced M (T.cell i).upperGap := by
  intro h
  obtain ⟨hc, hQ, hd, _, hp⟩ := T.equalUpper_competitor i M h
  have hle := hT.perimeter_le_of_distance_le hδ hc.le hQ hd
  exact (not_not.mp (hp.not.mp hle.not_gt)) h

theorem runSpacing : T.RunSpacing M :=
  fun i => ⟨hT.lowerRun_spaced hδ i, hT.upperRun_spaced hδ i⟩

end Maximizes

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice
