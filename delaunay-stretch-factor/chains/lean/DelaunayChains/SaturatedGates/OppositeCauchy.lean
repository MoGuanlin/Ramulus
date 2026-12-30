module

public import DelaunayChains.SaturatedGates.OppositeCrossings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open scoped Real

private theorem four_weights {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (p q r s : ℝ) :
    ((p - q) + (r - s)) ^ 2 / ((a + b) + (c + d)) ≤
      (p ^ 2 / a + q ^ 2 / b) + (r ^ 2 / c + s ^ 2 / d) := by
  let w : Fin 4 → ℝ := ![a, b, c, d]
  have hw : ∀ i ∈ Finset.univ, 0 < w i := by
    intro i _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  simpa [Fin.sum_univ_four, w, add_assoc, sub_eq_add_neg] using
    Finset.sq_sum_div_le_sum_sq_div Finset.univ ![p, -q, r, -s] hw

theorem opposite_cauchySchwarz {t₁ d₁ t₂ d₂ : ℝ}
    (ht₁ : 0 < t₁) (hd₁ : 0 < d₁) (ht₂ : 0 < t₂) (hd₂ : 0 < d₂) (y₁ φ₁ k₁ y₂ φ₂ k₂ : ℝ) :
    ((t₁ * k₁ - y₁ * Real.tan φ₁ * k₁) + (t₂ * k₂ - y₂ * Real.tan φ₂ * k₂)) ^ 2 /
        ((t₁ + d₁) + (t₂ + d₂)) ≤
      (t₁ + y₁ ^ 2 * Real.tan φ₁ ^ 2 / d₁) * k₁ ^ 2 +
      (t₂ + y₂ ^ 2 * Real.tan φ₂ ^ 2 / d₂) * k₂ ^ 2 := by
  have pair {t : ℝ} (ht : 0 < t) (d y φ k : ℝ) :
      (t * k) ^ 2 / t + (y * Real.tan φ * k) ^ 2 / d =
        (t + y ^ 2 * Real.tan φ ^ 2 / d) * k ^ 2 := by
    rw [mul_pow, sq t, mul_assoc, mul_div_cancel_left₀ _ ht.ne']
    ring
  refine (four_weights ht₁ hd₁ ht₂ hd₂ _ _ _ _).trans_eq ?_
  rw [pair ht₁, pair ht₂]

def crossingCoeff (φ φ₀ : ℝ) : ℝ :=
  Real.tan φ₀ + Real.tan φ₀ ^ 2 / (Real.tan φ - Real.tan φ₀)

theorem outerGap_mul_sub (z : ℂ) (φ₀ k : ℝ) :
    outerGap z φ₀ * k - z.im * Real.tan φ₀ * k = z.re * k := by
  rw [outerGap, add_mul, add_sub_cancel_right]

theorem crossing_contribution {z : ℂ} (hy : 0 < z.im) (φ φ₀ Λ k : ℝ) :
    (outerGap z φ₀ + z.im ^ 2 * Real.tan φ₀ ^ 2 / innerGap z φ φ₀) * k ^ 2 -
      (z.re + z.im * Λ) * k ^ 2 = z.im * k ^ 2 * (crossingCoeff φ φ₀ - Λ) := by
  rw [outerGap, innerGap, crossingCoeff, sq z.im, mul_assoc z.im z.im,
    mul_div_mul_left _ _ hy.ne']
  ring

theorem crossingCoeff_le {φ φ₀ : ℝ} (hφ : φ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₀ : φ₀ ∈ Set.Ioo (-(π / 2)) (π / 2)) (hω : φ - φ₀ ∈ Set.Ioo 0 π) :
    crossingCoeff φ φ₀ ≤ (1 + Real.cos (φ - φ₀)) / (2 * Real.sin (φ - φ₀)) := by
  have hc := Real.cos_pos_of_mem_Ioo hφ
  have hc₀ := Real.cos_pos_of_mem_Ioo h₀
  have hs := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
  have ht := sub_pos.mpr (Real.strictMonoOn_tan h₀ hφ (sub_pos.mp hω.1))
  have hd : Real.tan φ - Real.tan φ₀ =
      Real.sin (φ - φ₀) / (Real.cos φ * Real.cos φ₀) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      div_sub_div _ _ hc.ne' hc₀.ne', Real.sin_sub]
  calc
    crossingCoeff φ φ₀ = Real.tan φ₀ * Real.tan φ / (Real.tan φ - Real.tan φ₀) := by
      rw [crossingCoeff, add_div' _ _ _ ht.ne']
      congr 1
      ring
    _ = Real.sin φ₀ * Real.sin φ / Real.sin (φ - φ₀) := by
      rw [hd, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm,
        mul_comm (Real.cos φ₀), div_div_div_cancel_right₀ (mul_pos hc hc₀).ne']
    _ = (Real.cos (φ - φ₀) - Real.cos (φ₀ + φ)) / (2 * Real.sin (φ - φ₀)) := by
      rw [div_eq_div_iff hs.ne' (mul_pos two_pos hs).ne', Real.cos_sub, Real.cos_add]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [Real.neg_one_le_cos (φ₀ + φ)])
      (mul_pos two_pos hs).le

end DelaunayChains.SaturatedGates
