module

public import DelaunayDirect.SignChanges.ArctanSmall

@[expose] public section
namespace DelaunayDirect.SignChanges

open Real ExitInterval

namespace Machin

def d : ℕ := 10 ^ 18

def power (q i : ℕ) := q ^ (2 * i + 1)

theorem power_zero (q : ℕ) : power q 0 = q := by simp [power]

theorem power_succ (q i : ℕ) : power q (i + 1) = power q i * (q * q) := by
  rw [power, power, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega, pow_add, sq]

def denominator (q i : ℕ) := power q i * (2 * i + 1)

def roundedTerm (q i : ℕ) : ℤ :=
  (if i % 2 = 0 then 1 else -1) * ((d : ℤ) / denominator q i)

def ac (q n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), roundedTerm q i

def LoopChecks (q n : ℕ) : Prop :=
  d < power q (n + 1) ∧ q * q < 2 ^ 31 ∧ 2 * n + 1 < 2 ^ 31 ∧
    ∀ i : Fin (n + 1),
      0 < denominator q i ∧ denominator q i < 2 ^ 127 ∧ power q (i.val + 1) < 2 ^ 127 ∧
        (d : ℤ) / denominator q i < 2 ^ 62 ∧ |ac q i| < 2 ^ 63

theorem loop_checks : LoopChecks 5 13 ∧ LoopChecks 239 3 := by
  unfold LoopChecks
  decide

def p : ℤ := 16 * ac 5 13 - 4 * ac 239 3

theorem p_eq : p = 3141592653589793252 := by decide

theorem p_safe : -(2 ^ 62) < p ∧ p < 2 ^ 62 := by rw [p_eq]; decide

theorem term_error (q i : ℕ) :
    |(d : ℝ) * ArctanSmall.term (1 / q) i - roundedTerm q i| < 1 := by
  have he : (d : ℝ) * ArctanSmall.term (1 / q) i =
      (-1 : ℝ) ^ i * (d / (denominator q i : ℝ)) := by
    simp only [ArctanSmall.term, denominator, power, Nat.cast_mul, Nat.cast_pow,
      div_eq_mul_inv, mul_inv_rev]
    ring
  have hf : (d : ℤ) / denominator q i = ⌊(d : ℝ) / denominator q i⌋ := by
    rw [Int.floor_div_natCast, Int.floor_natCast]
  have hs : (if i % 2 = 0 then (1 : ℤ) else -1) = (-1) ^ i := by
    simp only [neg_one_pow_eq_ite, Nat.even_iff]
  rw [he, roundedTerm, hs, hf, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
  change |Int.fract ((d : ℝ) / denominator q i)| < 1
  rw [Int.abs_fract]
  exact Int.fract_lt_one _

theorem rounding_le (q n : ℕ) :
    |(d : ℝ) * (∑ i ∈ Finset.range (n + 1), ArctanSmall.term (1 / q) i) - ac q n| ≤
      ((n + 1 : ℕ) : ℝ) := by
  rw [ac, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ (1 : ℝ)
    (fun i _ => (term_error q i).le)

theorem scaled_remainder_lt {q n : ℕ} (hu : d < q ^ (2 * n + 3)) :
    |(d : ℝ) * arctan (1 / q) -
      (d : ℝ) * (∑ i ∈ Finset.range (n + 1), ArctanSmall.term (1 / q) i)| < 1 := by
  have h : (d : ℝ) < (q : ℝ) ^ (2 * n + 3) := by exact_mod_cast hu
  have ho : (1 : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * n + 3)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((ArctanSmall.remainder_le (1 / q) n).trans (div_le_self (by positivity) ho))
    (Nat.cast_nonneg d)) ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / q), div_pow, one_pow,
    ← mul_div_assoc, mul_one, div_lt_iff₀ ((Nat.cast_nonneg d).trans_lt h), one_mul]
  exact h

theorem ac_error {q n : ℕ} (hu : d < power q (n + 1)) :
    |(d : ℝ) * arctan (1 / q) - ac q n| ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
  rw [power, show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at hu
  rw [add_comm _ (1 : ℝ)]
  exact (abs_sub_le _ _ _).trans (add_le_add (scaled_remainder_lt hu).le (rounding_le q n))

theorem pi_eq : π = 16 * arctan (1 / 5) - 4 * arctan (1 / 239) := by
  have h₁ : 2 * arctan (1 / 5) = arctan (5 / 12) := by
    rw [two_mul_arctan] <;> norm_num
  have h₂ : 2 * arctan (5 / 12) = arctan (120 / 119) := by
    rw [two_mul_arctan] <;> norm_num
  have h₃ : arctan (120 / 119) - arctan (1 / 239) = π / 4 := by
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add, ← arctan_one] <;> norm_num
  linarith

theorem p_error : |(d : ℝ) * π - p| ≤ 300 := by
  have h₅ := ac_error loop_checks.1.1
  have h₂₃₉ := ac_error loop_checks.2.1
  refine le_trans (b := 16 * (14 + 1) + 4 * (4 + 1)) ?_ (by norm_num)
  rw [pi_eq, p]
  push_cast at h₅ h₂₃₉ ⊢
  rw [abs_le] at h₅ h₂₃₉ ⊢
  constructor <;> linarith

noncomputable def checkedHull := (rat (p - 300) d).hull (rat (p + 300) d)

theorem mem_checkedHull : π ∈ checkedHull.carrier := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by decide)
  obtain ⟨hl, hu⟩ := abs_le.mp p_error
  apply hull_covers (mem_rat _ _) (mem_rat _ _)
  refine Set.mem_uIcc_of_le ((div_le_iff₀ hd).mpr ?_) ((le_div_iff₀ hd).mpr ?_) <;>
    push_cast <;> linarith

theorem checkedHull_raw : checkedHull = raw 55267482437722 55267482437723 := by
  rw [checkedHull, p_eq, rat_raw _ (by decide), rat_raw _ (by decide)]
  norm_num [hull, raw, grid, d]

end Machin

noncomputable def piBox := (rat 31415926535897932 (10 ^ 16)).add (raw 0 1)

theorem piBox_raw : piBox = raw 55267482437722 55267482437724 := by
  rw [piBox, rat_raw _ (by decide)]
  dsimp only [raw, add]
  rw [← grid_add, ← grid_add]
  rfl

theorem Machin.inside : piBox.Covers Machin.checkedHull := by
  rw [piBox_raw, Machin.checkedHull_raw]
  norm_num [Covers, raw, grid]

theorem mem_piBox : π ∈ piBox.carrier :=
  Machin.inside.subset Machin.mem_checkedHull

end DelaunayDirect.SignChanges
