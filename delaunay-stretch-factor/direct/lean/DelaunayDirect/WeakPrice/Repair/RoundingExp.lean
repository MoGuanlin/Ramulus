module

public import DelaunayDirect.WeakPrice.Repair.RationalGrid
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace DelaunayDirect.WeakPrice.Repair

open Finset

theorem exp_tail_le_twice {x : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hr : x / (n.succ : ℝ) ≤ 1 / 2) :
    |Real.exp x - ∑ k ∈ range n, x ^ k / k.factorial| ≤
      2 * (x ^ n / n.factorial) := by
  have hn : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := n) (by rwa [hn])
  rw [hn, mul_comm] at h
  exact_mod_cast h

theorem pow_div_factorial_le_three_sixteenths_pow {x : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hxn : x ≤ (n : ℝ) / 16) :
    x ^ n / n.factorial ≤ (3 / 16 : ℝ) ^ n := by
  have hfac : (n : ℝ) ^ n / n.factorial ≤ 3 ^ n := by
    calc
      _ ≤ Real.exp n := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg _) n
      _ = Real.exp 1 ^ n := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le n
  calc
    _ ≤ ((n : ℝ) / 16) ^ n / n.factorial := by gcongr
    _ = ((n : ℝ) ^ n / n.factorial) / 16 ^ n := by rw [div_pow, div_right_comm]
    _ ≤ (3 : ℝ) ^ n / 16 ^ n := div_le_div_of_nonneg_right hfac (by positivity)
    _ = _ := (div_pow _ _ _).symm

namespace Level

variable (l : Level) {q : ℚ}

def expTerms : ℕ := 1024 * l.b + 1

theorem expTerms_pos : 0 < l.expTerms := Nat.succ_pos _

def expSumRat (q : ℚ) : ℚ := ∑ k ∈ range l.expTerms, q ^ k / k.factorial

theorem cast_expSumRat (q : ℚ) :
    (l.expSumRat q : ℝ) = ∑ k ∈ range l.expTerms, (q : ℝ) ^ k / k.factorial := by
  simp [expSumRat]

theorem one_le_expSumRat (hq : 0 ≤ q) : 1 ≤ l.expSumRat q := by
  have h := single_le_sum (f := fun k : ℕ => q ^ k / k.factorial)
    (fun k _ => by positivity) (mem_range.mpr l.expTerms_pos)
  simpa [expSumRat] using h

theorem expSumRat_le_exp (hq : 0 ≤ q) : (l.expSumRat q : ℝ) ≤ Real.exp q := by
  rw [l.cast_expSumRat]
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hq) _

theorem lt_expTerms_div_sixteen (hb : q < 64 * (l.b : ℚ)) :
    (q : ℝ) < (l.expTerms : ℝ) / 16 := by
  have h : (q : ℝ) < 64 * l.b := by exact_mod_cast hb
  unfold expTerms
  push_cast
  linarith

theorem exp_tail_ratio_lt (hb : q < 64 * (l.b : ℚ)) {k : ℕ} (hk : l.expTerms ≤ k) :
    (q : ℝ) / (k.succ : ℝ) < 1 / 16 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
  refine (lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp ?_
  exact (l.lt_expTerms_div_sixteen hb).trans_le
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ_of_le hk)) (by norm_num))

theorem expSumRat_tail_le (hq : 0 ≤ q) (hb : q < 64 * (l.b : ℚ)) :
    |Real.exp q - (l.expSumRat q : ℝ)| ≤
      2 * ((q : ℝ) ^ l.expTerms / l.expTerms.factorial) := by
  rw [l.cast_expSumRat]
  exact exp_tail_le_twice (by exact_mod_cast hq)
    ((l.exp_tail_ratio_lt hb le_rfl).le.trans (by norm_num))

theorem expSumRat_tail_le_pow (hq : 0 ≤ q) (hb : q < 64 * (l.b : ℚ)) :
    |Real.exp q - (l.expSumRat q : ℝ)| ≤ 2 * (3 / 16 : ℝ) ^ l.expTerms :=
  (l.expSumRat_tail_le hq hb).trans (mul_le_mul_of_nonneg_left
    (pow_div_factorial_le_three_sixteenths_pow (by exact_mod_cast hq)
      (l.lt_expTerms_div_sixteen hb).le) (by norm_num))

theorem expSumRat_tail_lt_quarter_pow (hq : 0 ≤ q) (hb : q < 64 * (l.b : ℚ)) :
    |Real.exp q - (l.expSumRat q : ℝ)| < 2 * (1 / 4 : ℝ) ^ l.expTerms :=
  (l.expSumRat_tail_le_pow hq hb).trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (by norm_num) (by norm_num) l.expTerms_pos.ne') (by norm_num))

theorem two_mul_quarter_pow_expTerms_lt :
    2 * (1 / 4 : ℝ) ^ l.expTerms < l.h / 4 := by
  calc
    _ = 2 / (2 : ℝ) ^ (2 * l.expTerms) := by
      rw [pow_mul, div_pow, one_pow, mul_one_div]
      norm_num
    _ < 1 / 2 ^ (48 * l.b + 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
      apply pow_lt_pow_right₀ (by norm_num)
      unfold expTerms
      have := l.large
      omega
    _ = _ := by rw [one_div, l.h_div_four_eq_inv_pow]

theorem expSumRat_error_lt (hq : 0 ≤ q) (hb : q < 64 * (l.b : ℚ)) :
    |(l.expSumRat q : ℝ) - Real.exp q| < l.h / 4 := by
  rw [abs_sub_comm]
  exact (l.expSumRat_tail_lt_quarter_pow hq hb).trans l.two_mul_quarter_pow_expTerms_lt

theorem expSumRat_two_abs {u : ℚ} (hu : |u| < 32 * (l.b : ℚ)) :
    (l.expSumRat (2 * |u|) : ℝ) ∈ Set.Icc 1 (Real.exp (2 * |(u : ℝ)|)) ∧
    |(l.expSumRat (2 * |u|) : ℝ) - Real.exp (2 * |(u : ℝ)|)| < l.h / 4 := by
  have hq : 0 ≤ 2 * |u| := by positivity
  have hb : 2 * |u| < 64 * (l.b : ℚ) := by linarith
  have hcast : ((2 * |u| : ℚ) : ℝ) = 2 * |(u : ℝ)| := by simp
  rw [← hcast]
  exact ⟨⟨by exact_mod_cast l.one_le_expSumRat hq, l.expSumRat_le_exp hq⟩,
    l.expSumRat_error_lt hq hb⟩

end Level

end DelaunayDirect.WeakPrice.Repair
