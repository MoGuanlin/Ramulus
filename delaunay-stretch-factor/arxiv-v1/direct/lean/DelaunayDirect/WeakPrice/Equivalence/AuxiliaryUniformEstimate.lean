module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryUniformReadings
import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryReadings
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set

variable {n M : ℕ} {V : ℝ} {w : ℝ → ℝ → ℝ}

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem exitHalfGap_castSucc (j : Fin n) :
    (D.cell j.castSucc).exitHalfGap = D.exitAngle j := by
  simp only [AuxiliaryCell.exitHalfGap, AuxiliaryCell.exitGap, D.d_internal, Option.elim_some,
    exitAngle, TerminalRefinement.oppositeAngle]

theorem entrySupplement_succ (j : Fin n) :
    (D.cell j.succ).entrySupplement = π - D.entryAngle j := by
  simp only [AuxiliaryCell.entrySupplement, AuxiliaryCell.entryGap, ← Fin.succ_castSucc,
    D.d_internal, Option.elim_some, entryAngle, TerminalRefinement.oppositeAngle]

theorem saturatedReading_drop_eq (w : ℝ → ℝ → ℝ) (j : Fin n) :
    D.saturatedExitReading w j.castSucc - D.saturatedEntryReading w j.succ =
      D.cutHalfLength j.castSucc.succ *
        (w (D.exitAngle j) (D.signedCutPosition j.castSucc.succ) -
          w (π - D.entryAngle j) (D.signedCutPosition j.castSucc.succ)) := by
  rw [D.saturatedExitReading_eq, D.saturatedEntryReading_eq, D.exitHalfGap_castSucc,
    D.entrySupplement_succ, ← Fin.succ_castSucc, add_sub_add_left_eq_sub, mul_sub]

theorem saturatedEntryReading_le_exitReading (hw : Candidate V w) (j : Fin n)
    (hj : D.exitAngle j + D.entryAngle j ≤ π) :
    D.saturatedEntryReading w j.succ ≤ D.saturatedExitReading w j.castSucc := by
  have hb : π - D.entryAngle j ∈ Ioo 0 π :=
    ⟨sub_pos.mpr (D.entryAngle_mem j).2, sub_lt_self _ (D.entryAngle_mem j).1⟩
  rw [← sub_nonneg, D.saturatedReading_drop_eq]
  exact mul_nonneg (div_nonneg dist_nonneg zero_le_two)
    (sub_nonneg.mpr (hw.2.2.1 _ (D.signedCutPosition_mem _)
      (D.exitAngle_mem j) hb (le_sub_iff_add_le.mpr hj)))

theorem terminalDistance_add_drops_le (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (hw : Passes V w) :
    D.boundary.terminalDistance D.develop +
      ∑ j : Fin n, (D.saturatedExitReading w j.castSucc - D.saturatedEntryReading w j.succ) ≤
        V + (V - 1) * ∑ i, (D.cell i).radius * D.meanDeficit i := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => D.saturatedReading_increment_le ht hp hw i)
  rwa [sum_reading_increments, D.saturatedExitReading_last, D.saturatedEntryReading_zero,
    sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum, D.sum_lengths, mul_one,
    ← Finset.mul_sum] at hs

theorem terminalDistance_le_of_passes (hlegal : D.WeaklyLegal) (ht : D.SeparatorsTight)
    (hp : D.OuterPathsShortest) (hw : Passes V w) :
    D.boundary.terminalDistance D.develop ≤
      V + (V - 1) * ∑ i, (D.cell i).radius * D.meanDeficit i := by
  refine le_trans (le_add_of_nonneg_right ?_) (D.terminalDistance_add_drops_le ht hp hw)
  exact Finset.sum_nonneg fun j _ =>
    sub_nonneg.mpr (D.saturatedEntryReading_le_exitReading hw.1 j (hlegal j))

theorem sum_radius_mul_normalizedUpperLength :
    ∑ i, (D.cell i).radius * D.normalizedUpperLength i =
      D.boundary.walkLength D.develop D.boundary.upperPath.val := by
  rw [D.boundary.walkLength_upperPath]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (D.cell i).radius_pos.ne'

theorem sum_radius_mul_normalizedLowerLength :
    ∑ i, (D.cell i).radius * D.normalizedLowerLength i =
      D.boundary.walkLength D.develop D.boundary.lowerPath.val := by
  rw [D.boundary.walkLength_lowerPath]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (D.cell i).radius_pos.ne'

theorem sum_radius_mul_meanLength (hp : D.OuterPathsShortest) :
    ∑ i, (D.cell i).radius * (D.normalizedUpperLength i + D.normalizedLowerLength i) / 2 =
      D.boundary.terminalDistance D.develop := by
  simp_rw [mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, D.sum_radius_mul_normalizedUpperLength,
    D.sum_radius_mul_normalizedLowerLength, hp.2, hp.1, add_self_div_two]

end AuxiliaryDevelopment

namespace AuxiliaryTest

variable {T : AuxiliaryTest n}

theorem RunSpacing.sum_radius_mul_meanDeficit_le (hs : T.RunSpacing M) (hM : 3 ≤ M)
    (hp : T.OuterPathsShortest) :
    ∑ i, (T.cell i).radius * T.meanDeficit i ≤ ((kappa M)⁻¹ - 1) * T.distance := by
  rw [distance, ← T.sum_radius_mul_meanLength hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (hs.meanDeficit_le hM i) (T.cell i).radius_pos.le).trans_eq ?_
  rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm]

theorem SelectionProperties.distance_le_of_passes (h : T.SelectionProperties M)
    (hM : 3 ≤ M) (hw : Passes V w) :
    T.distance ≤ V + (V - 1) * ((kappa M)⁻¹ - 1) * T.distance := by
  have hd := T.terminalDistance_le_of_passes (fun j => (T.strictlyLegal j).le)
    h.separatorsTight h.outerPathsShortest hw
  rw [mul_assoc (V - 1)]
  exact hd.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (h.runSpacing.sum_radius_mul_meanDeficit_le hM h.outerPathsShortest)
    (sub_nonneg.mpr hw.price_mem.1)) V)

end AuxiliaryTest

theorem Passes.distance_le_of_mem_eligibleDistances (hw : Passes V w) (hM : 3 ≤ M)
    {B : ℕ} {d : ℝ} (hd : d ∈ eligibleDistances M B) :
    d ≤ V + (V - 1) * ((kappa M)⁻¹ - 1) * d := by
  obtain ⟨_, _, _, h, rfl⟩ := hd
  exact h.distance_le_of_passes hM hw

theorem Passes.uniformEstimate (hw : Passes V w) : UniformEstimate V selectionDistances :=
  fun _ _ _ hM _ hd => hw.distance_le_of_mem_eligibleDistances hM hd

end DelaunayDirect.SaturatedPrice
