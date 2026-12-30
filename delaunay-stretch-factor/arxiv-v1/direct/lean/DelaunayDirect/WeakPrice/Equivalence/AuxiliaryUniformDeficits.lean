module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySelection
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryUniformLabels
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real TerminalRefinement

variable {n M : ℕ}

namespace BoundaryRun

variable {k : ℕ} {α : Fin k → ℝ}

theorem Spaced.half_gap_le (hs : Spaced M α) (hM : 3 ≤ M)
    (hg : ∑ x, α x ≤ 2 * π) (x : Fin k) : α x / 2 ≤ π / M := by
  obtain ⟨hMk, he⟩ := hs x.pos
  have hhalf : (∑ y, α y) / 2 ≤ π := by linarith only [hg]
  rw [he x, div_right_comm]
  exact (div_le_div_of_nonneg_right hhalf (Nat.cast_nonneg k)).trans
    (div_le_div_of_nonneg_left pi_pos.le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hMk))

theorem Spaced.kappa_mul_sum_le_sum_chord (hs : Spaced M α) (hM : 3 ≤ M)
    (hα : ∀ x, 0 < α x) (hg : ∑ x, α x ≤ 2 * π) :
    kappa M * (∑ x, α x) ≤ ∑ x, chord 1 (α x) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => kappa_mul_le_chord hM (hα x).le (hs.half_gap_le hM hg x)

theorem sum_chord_le_sum_gap (hα : ∀ x, 0 < α x) :
    ∑ x, chord 1 (α x) ≤ ∑ x, α x :=
  Finset.sum_le_sum fun x _ => (chord_le_arc zero_le_one (hα x).le).trans_eq (one_mul _)

end BoundaryRun

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem normalizedUpperLength_le_sum_gap (i : Fin (n + 1)) :
    D.normalizedUpperLength i ≤ ∑ y, (D.cell i).upperGap y := by
  rw [D.normalizedUpperLength_eq_sum_chord]
  exact BoundaryRun.sum_chord_le_sum_gap (D.cell i).upperGap_pos

theorem normalizedLowerLength_le_sum_gap (i : Fin (n + 1)) :
    D.normalizedLowerLength i ≤ ∑ x, (D.cell i).lowerGap x := by
  rw [D.normalizedLowerLength_eq_sum_chord]
  exact BoundaryRun.sum_chord_le_sum_gap (D.cell i).lowerGap_pos

theorem meanDeficit_nonneg (i : Fin (n + 1)) : 0 ≤ D.meanDeficit i :=
  div_nonneg (add_nonneg (sub_nonneg.mpr (D.normalizedUpperLength_le_sum_gap i))
    (sub_nonneg.mpr (D.normalizedLowerLength_le_sum_gap i))) zero_le_two

private theorem abs_half_sub_le_half_add {u l : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) :
    |(l - u) / 2| ≤ (u + l) / 2 :=
  abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem abs_labelRotation_le_span_sub_deficit (ht : D.SeparatorsTight)
    (hp : D.OuterPathsShortest) (i : Fin (n + 1)) :
    |D.labelRotation i| ≤ (D.cell i).entrySupplement - (D.cell i).exitHalfGap -
      D.meanDeficit i := by
  rw [D.labelRotation_eq ht hp, ← D.meanLength_eq_span_sub_deficit]
  exact abs_half_sub_le_half_add (D.normalizedUpperLength_nonneg i)
    (D.normalizedLowerLength_nonneg i)

theorem abs_labelRotation_le (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    |D.labelRotation i| ≤ (D.cell i).entrySupplement - (D.cell i).exitHalfGap :=
  (D.abs_labelRotation_le_span_sub_deficit ht hp i).trans (sub_le_self _ (D.meanDeficit_nonneg i))

theorem admissiblePair (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    AdmissiblePair (D.cutSign i.succ) (D.cutSign i.castSucc)
      (D.cell i).exitHalfGap (D.cell i).entrySupplement :=
  ⟨(D.cell i).exitHalfGap_nonneg, (D.cell i).exitHalfGap_lt_entrySupplement,
    (D.cell i).entrySupplement_le_pi, D.abs_cutSign _, D.abs_cutSign _,
    D.abs_labelRotation_le ht hp i⟩

theorem runRotation_sub_labelRotation_eq (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    (D.cell i).runRotation - D.labelRotation i =
      (((∑ x, (D.cell i).lowerGap x) - D.normalizedLowerLength i) -
       ((∑ y, (D.cell i).upperGap y) - D.normalizedUpperLength i)) / 2 := by
  rw [AuxiliaryCell.runRotation, D.labelRotation_eq ht hp, ← sub_div, sub_sub_sub_comm]

theorem abs_runRotation_sub_labelRotation_le (ht : D.SeparatorsTight)
    (hp : D.OuterPathsShortest) (i : Fin (n + 1)) :
    |(D.cell i).runRotation - D.labelRotation i| ≤ D.meanDeficit i := by
  rw [D.runRotation_sub_labelRotation_eq ht hp]
  exact abs_half_sub_le_half_add (sub_nonneg.mpr (D.normalizedUpperLength_le_sum_gap i))
    (sub_nonneg.mpr (D.normalizedLowerLength_le_sum_gap i))

end AuxiliaryDevelopment

namespace AuxiliaryTest

variable {T : AuxiliaryTest n}

theorem RunSpacing.normalizedUpperLength_bounds (hs : T.RunSpacing M) (hM : 3 ≤ M)
    (i : Fin (n + 1)) :
    kappa M * (∑ y, (T.cell i).upperGap y) ≤ T.normalizedUpperLength i ∧
      T.normalizedUpperLength i ≤ ∑ y, (T.cell i).upperGap y := by
  refine ⟨?_, T.normalizedUpperLength_le_sum_gap i⟩
  rw [T.normalizedUpperLength_eq_sum_chord]
  exact (hs i).2.kappa_mul_sum_le_sum_chord hM (T.cell i).upperGap_pos
    (T.cell i).sum_upperGap_mem_Ico.2.le

theorem RunSpacing.normalizedLowerLength_bounds (hs : T.RunSpacing M) (hM : 3 ≤ M)
    (i : Fin (n + 1)) :
    kappa M * (∑ x, (T.cell i).lowerGap x) ≤ T.normalizedLowerLength i ∧
      T.normalizedLowerLength i ≤ ∑ x, (T.cell i).lowerGap x := by
  refine ⟨?_, T.normalizedLowerLength_le_sum_gap i⟩
  rw [T.normalizedLowerLength_eq_sum_chord]
  exact (hs i).1.kappa_mul_sum_le_sum_chord hM (T.cell i).lowerGap_pos
    (T.cell i).sum_lowerGap_mem_Ico.2.le

theorem RunSpacing.meanDeficit_le (hs : T.RunSpacing M) (hM : 3 ≤ M) (i : Fin (n + 1)) :
    T.meanDeficit i ≤ ((kappa M)⁻¹ - 1) *
      (T.normalizedUpperLength i + T.normalizedLowerLength i) / 2 := by
  have h := add_le_add (hs.normalizedUpperLength_bounds hM i).1
    (hs.normalizedLowerLength_bounds hM i).1
  rw [← mul_add, ← le_inv_mul_iff₀ (kappa_pos hM)] at h
  rw [AuxiliaryDevelopment.meanDeficit, sub_add_sub_comm, sub_mul, one_mul]
  exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) zero_le_two

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice
