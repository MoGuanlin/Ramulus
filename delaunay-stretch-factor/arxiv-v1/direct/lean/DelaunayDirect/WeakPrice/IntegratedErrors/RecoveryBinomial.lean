module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryMeasures
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.Bernstein

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors.Grid

open Set

variable {n : ℕ} {t : ℝ}

private theorem edgeDensity_div_eq_aeval (i : Fin n) (t : ℝ) :
    edgeDensity i t / n = Polynomial.aeval t (bernsteinPolynomial ℝ (n - 1) i.val) := by
  rw [edgeDensity, mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr i.pos.ne')]
  simp [bernsteinPolynomial, mul_assoc]

theorem sum_edgeDensity_div (hn : 0 < n) (t : ℝ) :
    ∑ i : Fin n, edgeDensity i t / n = 1 := by
  simp_rw [edgeDensity_div_eq_aeval]
  simpa only [map_sum, Nat.sub_add_cancel hn, Finset.sum_range, map_one] using
    congrArg (Polynomial.aeval t) (bernsteinPolynomial.sum ℝ (n - 1))

theorem binomial_variance (hn : 0 < n) (t : ℝ) :
    ∑ i : Fin n, ((n - 1 : ℝ) * t - i.val) ^ 2 * (edgeDensity i t / n) =
      (n - 1 : ℝ) * t * (1 - t) := by
  simp_rw [edgeDensity_div_eq_aeval]
  simpa only [map_sum, Nat.sub_add_cancel hn, Finset.sum_range, nsmul_eq_mul, map_mul,
    map_pow, map_sub, map_one, map_natCast, Polynomial.aeval_X, Nat.cast_sub hn,
    Nat.cast_one] using congrArg (Polynomial.aeval t) (bernsteinPolynomial.variance ℝ (n - 1))

theorem binomial_abs_deviation_le (hn : 0 < n) (ht : t ∈ Icc 0 1) :
    ∑ i : Fin n, edgeDensity i t / n * |(n - 1 : ℝ) * t - i.val| ≤
      Real.sqrt ((n - 1 : ℝ) * t * (1 - t)) := by
  have hp (i : Fin n) : 0 ≤ edgeDensity i t / n :=
    div_nonneg (edgeDensity_nonneg i ht) (Nat.cast_nonneg n)
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (∑ i : Fin n, edgeDensity i t / n) *
        ∑ i : Fin n, ((n - 1 : ℝ) * t - i.val) ^ 2 * (edgeDensity i t / n) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hp i)
        (fun i _ => mul_nonneg (sq_nonneg _) (hp i)) ?_
      intro i _
      rw [mul_pow, sq_abs]
      exact le_of_eq (by ring)
    _ = _ := by rw [sum_edgeDensity_div hn, binomial_variance hn, one_mul]

theorem binomial_displacement_le_stdDev (hn : 0 < n) (ht : t ∈ Icc 0 1) :
    ∑ i : Fin n, edgeDensity i t / n * |unitCenter i - t| ≤
      (Real.sqrt ((n - 1 : ℝ) * t * (1 - t)) + |1 / 2 - t|) / n := by
  have hcenter (i : Fin n) :
      |unitCenter i - t| ≤ (|(n - 1 : ℝ) * t - i.val| + |1 / 2 - t|) / n := by
    rw [show unitCenter i - t = ((1 / 2 - t) - ((n - 1 : ℝ) * t - i.val)) / n by
          unfold unitCenter
          field_simp
          ring,
        abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), add_comm]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg n)
  calc
    _ ≤ ∑ i : Fin n, (edgeDensity i t / n * |(n - 1 : ℝ) * t - i.val| +
        edgeDensity i t / n * |1 / 2 - t|) / n := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hcenter i)
        (div_nonneg (edgeDensity_nonneg i ht) (Nat.cast_nonneg n))
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, sum_edgeDensity_div hn,
        one_mul]
      exact div_le_div_of_nonneg_right (add_le_add_left (binomial_abs_deviation_le hn ht) _)
        (Nat.cast_nonneg n)

theorem binomial_displacement_le (hn : 0 < n) (ht : t ∈ Icc 0 1) :
    ∑ i : Fin n, edgeDensity i t / n * |unitCenter i - t| ≤ 2 / Real.sqrt n := by
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hv : Real.sqrt ((n - 1 : ℝ) * t * (1 - t)) ≤ Real.sqrt n := by
    rw [mul_assoc]
    apply Real.sqrt_le_sqrt
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hn')
      ((w_le_quarter t).trans (by norm_num))).trans (sub_le_self _ zero_le_one)
  have hd : |1 / 2 - t| ≤ Real.sqrt n := by
    refine le_trans ?_ (Real.one_le_sqrt.mpr hn')
    rw [abs_le]
    constructor <;> linarith only [ht.1, ht.2]
  refine (binomial_displacement_le_stdDev hn ht).trans ?_
  calc
    _ ≤ 2 * Real.sqrt n / n := by
      rw [two_mul]
      exact div_le_div_of_nonneg_right (add_le_add hv hd) (Nat.cast_nonneg n)
    _ = _ := by rw [mul_div_assoc, Real.sqrt_div_self', mul_one_div]

end DelaunayDirect.WeakPrice.IntegratedErrors.Grid
