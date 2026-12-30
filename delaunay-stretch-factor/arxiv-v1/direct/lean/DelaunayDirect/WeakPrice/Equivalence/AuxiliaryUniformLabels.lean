module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryUniformGeometry
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryBoundaryOrientation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Real TerminalRefinement

variable {n : ℕ} (D : AuxiliaryDevelopment n)

def lowerLabel (a : Fin (n + 2)) : ℝ :=
  D.boundary.sourceLabel D.develop (D.boundary.lowerCut a)

def upperLabel (a : Fin (n + 2)) : ℝ :=
  D.boundary.sourceLabel D.develop (D.boundary.upperCut a)

def cutMean (a : Fin (n + 2)) : ℝ := (D.upperLabel a + D.lowerLabel a) / 2

def cutSign (a : Fin (n + 2)) : ℝ := if D.lowerLabel a ≤ D.upperLabel a then 1 else -1

def cutHalfLength (a : Fin (n + 2)) : ℝ :=
  dist (D.atCut Separator.L a) (D.atCut Separator.U a) / 2

@[simp] theorem abs_cutSign (a : Fin (n + 2)) : |D.cutSign a| = 1 := by
  unfold cutSign
  split <;> simp

@[simp] theorem cutMean_zero : D.cutMean 0 = 0 := by
  simp [cutMean, lowerLabel, upperLabel]

@[simp] theorem cutMean_last :
    D.cutMean (Fin.last _) = D.boundary.terminalDistance D.develop := by
  simp [cutMean, lowerLabel, upperLabel, add_self_div_two]

@[simp] theorem cutHalfLength_zero : D.cutHalfLength 0 = 0 := by simp [cutHalfLength]

@[simp] theorem cutHalfLength_last : D.cutHalfLength (Fin.last _) = 0 := by
  simp [cutHalfLength]

theorem cutHalfLength_internal (j : Fin n) :
    D.cutHalfLength j.castSucc.succ = dist (D.separator j).L (D.separator j).U / 2 := by
  rw [cutHalfLength, D.atCut_internal, D.atCut_internal]

theorem abs_sub_cutLabels (ht : D.SeparatorsTight) (a : Fin (n + 2)) :
    |D.upperLabel a - D.lowerLabel a| = 2 * D.cutHalfLength a := by
  cases a using Fin.cases with
  | zero => simp [upperLabel, lowerLabel]
  | succ i =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [D.cutHalfLength_internal, mul_div_cancel₀ _ two_ne_zero]
      exact ht j
    · simp [Fin.succ_last, upperLabel, lowerLabel]

theorem sub_cutLabels (ht : D.SeparatorsTight) (a : Fin (n + 2)) :
    D.upperLabel a - D.lowerLabel a = D.cutSign a * (2 * D.cutHalfLength a) := by
  rw [← D.abs_sub_cutLabels ht, cutSign]
  split
  next h => rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  next h => rw [neg_one_mul, abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), neg_neg]

theorem cutLabels (ht : D.SeparatorsTight) (a : Fin (n + 2)) :
    D.lowerLabel a = D.cutMean a - D.cutSign a * D.cutHalfLength a ∧
    D.upperLabel a = D.cutMean a + D.cutSign a * D.cutHalfLength a := by
  unfold cutMean
  constructor <;> linarith only [D.sub_cutLabels ht a]

def exitMean (i : Fin (n + 1)) : ℝ := D.cutMean i.succ / (D.cell i).radius

def entryMean (i : Fin (n + 1)) : ℝ := D.cutMean i.castSucc / (D.cell i).radius

theorem radius_mul_exitMean (i : Fin (n + 1)) :
    (D.cell i).radius * D.exitMean i = D.cutMean i.succ :=
  mul_div_cancel₀ _ (D.cell i).radius_pos.ne'

theorem radius_mul_entryMean (i : Fin (n + 1)) :
    (D.cell i).radius * D.entryMean i = D.cutMean i.castSucc :=
  mul_div_cancel₀ _ (D.cell i).radius_pos.ne'

theorem cutHalfLength_exit (i : Fin (n + 1)) :
    D.cutHalfLength i.succ = (D.cell i).radius * sin (D.cell i).exitHalfGap := by
  rw [cutHalfLength, D.atCut_succ, D.atCut_succ, (D.cell i).dist_exit_endpoints,
    mul_assoc, mul_div_cancel_left₀ _ two_ne_zero]

theorem cutHalfLength_entry (i : Fin (n + 1)) :
    D.cutHalfLength i.castSucc = (D.cell i).radius * sin (D.cell i).entrySupplement := by
  rw [cutHalfLength, D.atCut_castSucc, D.atCut_castSucc, (D.cell i).dist_entry_endpoints,
    mul_assoc, mul_div_cancel_left₀ _ two_ne_zero]

private theorem normalized_cutLabels (ht : D.SeparatorsTight) (a : Fin (n + 2))
    {ρ α : ℝ} (hρ : 0 < ρ) (hd : D.cutHalfLength a = ρ * sin α) :
    D.lowerLabel a / ρ = D.cutMean a / ρ - D.cutSign a * sin α ∧
    D.upperLabel a / ρ = D.cutMean a / ρ + D.cutSign a * sin α := by
  have hs : D.cutSign a * D.cutHalfLength a / ρ = D.cutSign a * sin α := by
    rw [hd, mul_div_assoc, mul_div_cancel_left₀ _ hρ.ne']
  obtain ⟨hl, hu⟩ := D.cutLabels ht a
  simp only [hl, hu, sub_div, add_div, hs, and_self]

theorem exitLabels (ht : D.SeparatorsTight) (i : Fin (n + 1)) :
    D.lowerLabel i.succ / (D.cell i).radius =
      D.exitMean i - D.cutSign i.succ * sin (D.cell i).exitHalfGap ∧
    D.upperLabel i.succ / (D.cell i).radius =
      D.exitMean i + D.cutSign i.succ * sin (D.cell i).exitHalfGap :=
  D.normalized_cutLabels ht _ (D.cell i).radius_pos (D.cutHalfLength_exit i)

theorem entryLabels (ht : D.SeparatorsTight) (i : Fin (n + 1)) :
    D.lowerLabel i.castSucc / (D.cell i).radius =
      D.entryMean i - D.cutSign i.castSucc * sin (D.cell i).entrySupplement ∧
    D.upperLabel i.castSucc / (D.cell i).radius =
      D.entryMean i + D.cutSign i.castSucc * sin (D.cell i).entrySupplement :=
  D.normalized_cutLabels ht _ (D.cell i).radius_pos (D.cutHalfLength_entry i)

def normalizedUpperLength (i : Fin (n + 1)) : ℝ :=
  D.boundary.upperRunLength D.develop i / (D.cell i).radius

def normalizedLowerLength (i : Fin (n + 1)) : ℝ :=
  D.boundary.lowerRunLength D.develop i / (D.cell i).radius

private theorem chord_div_radius {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ) :
    chord ρ g / ρ = chord 1 g := by
  rw [chord, chord, mul_comm 2 ρ, mul_assoc, mul_div_cancel_left₀ _ hρ.ne', mul_one]

theorem normalizedUpperLength_eq_sum_chord (i : Fin (n + 1)) :
    D.normalizedUpperLength i = ∑ y, chord 1 ((D.cell i).upperGap y) := by
  rw [normalizedUpperLength, D.upperRunLength_eq_sum_chord, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => chord_div_radius (D.cell i).radius_pos _

theorem normalizedLowerLength_eq_sum_chord (i : Fin (n + 1)) :
    D.normalizedLowerLength i = ∑ x, chord 1 ((D.cell i).lowerGap x) := by
  rw [normalizedLowerLength, D.lowerRunLength_eq_sum_chord, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => chord_div_radius (D.cell i).radius_pos _

theorem normalizedUpperLength_nonneg (i : Fin (n + 1)) : 0 ≤ D.normalizedUpperLength i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (D.cell i).radius_pos.le

theorem normalizedLowerLength_nonneg (i : Fin (n + 1)) : 0 ≤ D.normalizedLowerLength i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (D.cell i).radius_pos.le

def labelRotation (i : Fin (n + 1)) : ℝ :=
  Δ (D.cutSign i.succ) (D.cutSign i.castSucc) (D.cell i).exitHalfGap (D.cell i).entrySupplement

def meanDeficit (i : Fin (n + 1)) : ℝ :=
  (((∑ y, (D.cell i).upperGap y) - D.normalizedUpperLength i) +
   ((∑ x, (D.cell i).lowerGap x) - D.normalizedLowerLength i)) / 2

theorem normalizedUpperLength_eq (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    D.normalizedUpperLength i = D.exitMean i - D.entryMean i - D.labelRotation i := by
  rw [normalizedUpperLength, ← (D.boundary.upperPath_shortest_iff D.develop).mp hp.2 i]
  change (D.upperLabel i.succ - D.upperLabel i.castSucc) / _ = _
  rw [sub_div, (D.exitLabels ht i).2, (D.entryLabels ht i).2, labelRotation, Δ]
  ring

theorem normalizedLowerLength_eq (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    D.normalizedLowerLength i = D.exitMean i - D.entryMean i + D.labelRotation i := by
  rw [normalizedLowerLength, ← (D.boundary.lowerPath_shortest_iff D.develop).mp hp.1 i]
  change (D.lowerLabel i.succ - D.lowerLabel i.castSucc) / _ = _
  rw [sub_div, (D.exitLabels ht i).1, (D.entryLabels ht i).1, labelRotation, Δ]
  ring

theorem labelRotation_eq (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    D.labelRotation i = (D.normalizedLowerLength i - D.normalizedUpperLength i) / 2 := by
  rw [D.normalizedLowerLength_eq ht hp, D.normalizedUpperLength_eq ht hp]
  ring

theorem exitMean_sub_entryMean (hp : D.OuterPathsShortest) (i : Fin (n + 1)) :
    D.exitMean i - D.entryMean i =
      (D.normalizedUpperLength i + D.normalizedLowerLength i) / 2 := by
  rw [normalizedUpperLength, normalizedLowerLength,
    ← (D.boundary.upperPath_shortest_iff D.develop).mp hp.2 i,
    ← (D.boundary.lowerPath_shortest_iff D.develop).mp hp.1 i]
  unfold exitMean entryMean cutMean upperLabel lowerLabel
  ring

theorem meanLength_eq_span_sub_deficit (i : Fin (n + 1)) :
    (D.normalizedUpperLength i + D.normalizedLowerLength i) / 2 =
      (D.cell i).entrySupplement - (D.cell i).exitHalfGap - D.meanDeficit i := by
  unfold meanDeficit
  linarith only [(D.cell i).sum_runGaps]

theorem exitMean_sub_entryMean_eq_span_sub_deficit (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    D.exitMean i - D.entryMean i =
      (D.cell i).entrySupplement - (D.cell i).exitHalfGap - D.meanDeficit i :=
  (D.exitMean_sub_entryMean hp i).trans (D.meanLength_eq_span_sub_deficit i)

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
