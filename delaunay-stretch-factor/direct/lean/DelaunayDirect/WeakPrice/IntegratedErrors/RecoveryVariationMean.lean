module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryDensity
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

namespace Grid

variable {n : ℕ}

theorem sum_endpointVariationBound (hn : 0 < n) :
    ∑ i : Fin n, endpointVariationBound i.val =
      2 + ∑ j ∈ Finset.range (n - 1), 1 / Real.sqrt (j + 1 : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range, add_comm]
  simpa only [Nat.sub_add_cancel hn, endpointVariationBound_zero, endpointVariationBound_succ]
    using Finset.sum_range_succ' endpointVariationBound (n - 1)

theorem mean_edgeLawVariation_le_sum (hn : 0 < n) :
    1 / (n : ℝ) * ∑ i : Fin n, edgeLawVariation i ≤
      (4 + 2 * ∑ j ∈ Finset.range (n - 1), 1 / Real.sqrt (j + 1 : ℝ)) / n := by
  have hrev : ∑ i : Fin n, endpointVariationBound i.rev.val =
      ∑ i : Fin n, endpointVariationBound i.val :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin n => endpointVariationBound i.val)
  rw [one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  refine (Finset.sum_le_sum fun i _ => edgeLawVariation_le i).trans_eq ?_
  rw [Finset.sum_add_distrib, hrev, sum_endpointVariationBound hn]
  ring

private theorem one_div_sqrt_succ_le (j : ℕ) :
    1 / Real.sqrt (j + 1 : ℝ) ≤ 2 * (Real.sqrt (j + 1 : ℝ) - Real.sqrt j) := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j),
    Real.sq_sqrt (by positivity : 0 ≤ (j + 1 : ℝ)),
    sq_nonneg (Real.sqrt (j + 1 : ℝ) - Real.sqrt j)]

theorem sum_one_div_sqrt_succ_le (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / Real.sqrt (j + 1 : ℝ) ≤ 2 * Real.sqrt k := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, 2 * (Real.sqrt (j + 1 : ℝ) - Real.sqrt j) :=
      Finset.sum_le_sum fun j _ => one_div_sqrt_succ_le j
    _ = _ := by
      simp_rw [← Nat.cast_succ, ← Finset.mul_sum]
      rw [Finset.sum_range_sub (fun j => Real.sqrt j), Nat.cast_zero, Real.sqrt_zero, sub_zero]

theorem variationBound_div_le (hn : 0 < n) :
    (4 + 2 * ∑ j ∈ Finset.range (n - 1), 1 / Real.sqrt (j + 1 : ℝ)) / n ≤
      8 / Real.sqrt n := by
  have h₁ : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have h₂ : Real.sqrt ↑(n - 1) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le n 1))
  calc
    _ ≤ 8 * Real.sqrt n / n := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      linarith only [h₁, h₂, sum_one_div_sqrt_succ_le (n - 1)]
    _ = _ := by rw [mul_div_assoc, Real.sqrt_div_self', mul_one_div]

theorem mean_edgeLawVariation_le (hn : 0 < n) :
    1 / (n : ℝ) * ∑ i : Fin n, edgeLawVariation i ≤ 8 / Real.sqrt n :=
  (mean_edgeLawVariation_le_sum hn).trans (variationBound_div_le hn)

def cellMean (a : Cell n → ℝ) : ℝ := (∑ C, a C) / (n : ℝ) ^ 3

theorem cellMean_mono {a b : Cell n → ℝ} (hab : ∀ C, a C ≤ b C) :
    cellMean a ≤ cellMean b :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun C _ => hab C) (by positivity)

theorem cellMean_add (a b : Cell n → ℝ) :
    cellMean (fun C => a C + b C) = cellMean a + cellMean b := by
  simp only [cellMean, Finset.sum_add_distrib, add_div]

theorem cellMean_const_mul (x : ℝ) (a : Cell n → ℝ) :
    cellMean (fun C => x * a C) = x * cellMean a := by
  rw [cellMean, ← Finset.mul_sum, mul_div_assoc, cellMean]

theorem cellMean_const (hn : 0 < n) (x : ℝ) :
    cellMean (fun _ : Cell n => x) = x := by
  simp only [cellMean, Finset.sum_const, Finset.card_univ, Cell, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp

theorem sum_cellLawVariation (n : ℕ) :
    ∑ C : Cell n, cellLawVariation C =
      3 * (n : ℝ) ^ 2 * ∑ i : Fin n, edgeLawVariation i := by
  simp only [cellLawVariation, Fintype.sum_prod_type, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]
  ring

theorem cellMean_cellLawVariation_eq (hn : 0 < n) :
    cellMean (cellLawVariation (n := n)) =
      3 * (1 / (n : ℝ) * ∑ i : Fin n, edgeLawVariation i) := by
  rw [cellMean, sum_cellLawVariation]
  field_simp

theorem cellMean_cellLawVariation_le (hn : 0 < n) :
    cellMean (cellLawVariation (n := n)) ≤ 24 / Real.sqrt n := by
  rw [cellMean_cellLawVariation_eq hn]
  calc
    _ ≤ 3 * (8 / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (mean_edgeLawVariation_le hn) (by norm_num)
    _ = _ := by ring

theorem sum_cellVolume_mul_eq_two_mul_cellMean (a : Cell n → ℝ) :
    ∑ C, cellVolume n * a C = 2 * cellMean a := by
  rw [← Finset.mul_sum, cellVolume, cellMean, div_mul_eq_mul_div, mul_div_assoc]

end Grid

theorem Trial.J_eq_two_mul_cellMean {m : ℕ} (p : Trial m) (h : ∀ C, p.monoSlack C = 0) :
    p.J = 2 * Grid.cellMean p.s := by
  simp only [Trial.J, h, add_zero, Grid.sum_cellVolume_mul_eq_two_mul_cellMean]

end DelaunayDirect.WeakPrice.IntegratedErrors
