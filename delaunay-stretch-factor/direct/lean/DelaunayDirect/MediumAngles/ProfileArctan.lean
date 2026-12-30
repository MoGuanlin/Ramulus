module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect.MediumAngles

open Real Set

noncomputable section

@[irreducible] def arctanPartial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1) ^ i * x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)

theorem arctanPartial_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (arctanPartial n) (∑ i ∈ Finset.range n, (-x ^ 2) ^ i) x := by
  unfold arctanPartial
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine (((hasDerivAt_pow (2 * i + 1) x).const_mul ((-1 : ℝ) ^ i)).div_const
    ((2 * i + 1 : ℕ) : ℝ)).congr_deriv ?_
  rw [Nat.add_sub_cancel, pow_mul, neg_eq_neg_one_mul (x ^ 2), mul_pow]
  field_simp

theorem arctanRemainder_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (-1) ^ n * (arctan y - arctanPartial n y))
      ((x ^ 2) ^ n / (1 + x ^ 2)) x := by
  refine (((hasDerivAt_arctan x).sub (arctanPartial_hasDerivAt n x)).const_mul
    ((-1 : ℝ) ^ n)).congr_deriv ?_
  have hg := geom_sum_mul_neg (-x ^ 2) n
  rw [sub_neg_eq_add] at hg
  rw [div_sub' (by positivity), mul_comm (1 + x ^ 2), hg, sub_sub_cancel, ← mul_div_assoc, ← mul_pow,
    neg_one_mul, neg_neg]

theorem arctanRemainder_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1) ^ n * (arctan x - arctanPartial n x) := by
  have hm := monotone_of_hasDerivAt_nonneg (arctanRemainder_hasDerivAt n)
    (fun y => by dsimp; positivity)
  simpa [arctanPartial] using hm hx

theorem arctanPartial_error (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |arctan x - arctanPartial n x| ≤ x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
  have h := arctanRemainder_nonneg (n + 1) hx
  rw [arctanPartial, Finset.sum_range_succ, pow_succ, mul_neg_one, sub_add_eq_sub_sub,
    neg_mul, mul_sub, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← two_mul,
    Even.neg_one_pow (even_two_mul n), one_mul] at h
  have he := abs_of_nonneg (arctanRemainder_nonneg n hx)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at he
  rw [he, arctanPartial]
  exact sub_nonpos.mp (neg_nonneg.mp h)

theorem arctanPartial_error_of_abs_le (n : ℕ) {x r : ℝ} (hx : |x| ≤ r) :
    |arctan x - arctanPartial n x| ≤ r ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
  have h := (arctanPartial_error n (abs_nonneg x)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity))
  rcases le_total 0 x with hx' | hx'
  · rwa [abs_of_nonneg hx'] at h
  rw [abs_of_nonpos hx', arctan_neg] at h
  have he : arctanPartial n (-x) = -arctanPartial n x := by
    simp only [arctanPartial, Odd.neg_pow (odd_two_mul_add_one _), mul_neg, neg_div,
      Finset.sum_neg_distrib]
  rwa [he, neg_sub_neg, abs_sub_comm] at h

theorem arctan_half_error {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |arctan x - arctanPartial 27 x| < 1 / 2 ^ 44 :=
  (arctanPartial_error_of_abs_le 27 hx).trans_lt (by norm_num)

theorem arctan_small_error {x : ℝ} (hx : |x| ≤ 1 / 5) :
    |arctan x - arctanPartial 10 x| < 1 / 2 ^ 44 :=
  (arctanPartial_error_of_abs_le 10 hx).trans_lt (by norm_num)

theorem arctan_half_bounds : arctan (1 / 2) ∈ Ioo 0.463647609 0.463647610 := by
  have he := abs_lt.mp (arctan_half_error (x := 1 / 2) (by norm_num))
  norm_num [arctanPartial, Finset.sum_range_succ] at he
  constructor <;> linarith only [he.1, he.2]

theorem arctan_split_half {p : ℝ} (hp : 0 ≤ p) :
    arctan p = arctan (1 / 2) + arctan ((2 * p - 1) / (2 + p)) := by
  have hd : 0 < 2 + p := by positivity
  have h : 1 / 2 * ((2 * p - 1) / (2 + p)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hd]
    linarith
  rw [arctan_add h]
  congr 1
  rw [eq_div_iff (sub_pos.mpr h).ne']
  field_simp
  ring

end

end DelaunayDirect.MediumAngles
