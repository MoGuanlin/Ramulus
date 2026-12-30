module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.Parameters
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

def η (b : ℕ) : ℝ := (2 : ℝ) ^ (-(100 * T b))
def Y (b : ℕ) : ℝ := (2 : ℝ) ^ (20 * T b)
def z₀ (b : ℕ) : ℝ := (1 + exp (2 * (T b + 1)))⁻¹

abbrev Center := ℝ × ℝ × ℝ

def centerBox (b : ℕ) : Set Center :=
  Icc (s b / (1 + s b)) (1 / (1 + s b)) ×ˢ
    Icc (-1 + 4 * η b) (1 - 4 * η b) ×ˢ Icc (z₀ b) (1 - z₀ b)

def enlargedBox (b : ℕ) (p : Center) : Set State :=
  Icc (M b - 1) (2 * M b + 1) ×ˢ Icc (p.1 - 2 * η b) (p.1 + 2 * η b) ×ˢ
    Icc (p.2.1 - 2 * η b) (p.2.1 + 2 * η b) ×ˢ Icc (p.2.2 - 2 * η b) (p.2.2 + 2 * η b)

theorem η_pos (b : ℕ) : 0 < η b := rpow_pos_of_pos zero_lt_two _
theorem T_pos (b : ℕ) : 0 < T b := pow_pos (inv_pos.mpr (ε_pos b)) _
theorem M_pos (b : ℕ) : 0 < M b := pow_pos (inv_pos.mpr (ε_pos b)) _
theorem one_le_Y (b : ℕ) : 1 ≤ Y b :=
  one_le_rpow one_le_two (mul_nonneg (by norm_num) (T_pos b).le)

variable {b : ℕ} {p : Center} {σ t k z : ℝ}

private theorem pow_lower (hb : 32 ≤ b) : 32 ≤ (2 : ℝ) ^ b :=
  le_trans (by norm_num : (32 : ℝ) ≤ 2 ^ 5)
    (pow_le_pow_right₀ one_le_two (by omega : 5 ≤ b))

theorem T_gt (hb : 32 ≤ b) : 500 * (b : ℝ) < T b := by
  have h : (b : ℝ) < 2 ^ b := by exact_mod_cast Nat.lt_two_pow_self (n := b)
  rw [T, ε_eq_inv_pow, inv_inv, pow_succ]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    ((by norm_num : (500 : ℝ) ≤ 32 ^ 2).trans (pow_le_pow_left₀ (by norm_num) (pow_lower hb) 2))
    h (by positivity) (by positivity)

theorem T_large (hb : 32 ≤ b) : 3 < T b := by
  have h : (32 : ℝ) ≤ b := by exact_mod_cast hb
  linarith only [h, T_gt hb]

theorem M_div_T_gt (hb : 32 ≤ b) : 10 ^ 4 < M b / T b := by
  rw [lt_div_iff₀ (T_pos b), M, T, ε_eq_inv_pow, inv_inv, show 10 = 7 + 3 by rfl, pow_add]
  exact mul_lt_mul_of_pos_right ((by norm_num : (10 : ℝ) ^ 4 < 32 ^ 7).trans_le
    (pow_le_pow_left₀ (by norm_num) (pow_lower hb) 7)) (by positivity)

theorem M_gt (hb : 32 ≤ b) : 10 ^ 4 * T b < M b :=
  (lt_div_iff₀ (T_pos b)).mp (M_div_T_gt hb)

theorem exp_le_z₀ (hb : 32 ≤ b) : exp (-(3 * T b)) ≤ z₀ b := by
  rw [z₀, exp_neg, inv_le_inv₀ (exp_pos _) (by positivity)]
  have h := T_large hb
  calc
    _ ≤ 2 * exp (2 * (T b + 1)) := by linarith only [one_le_exp (by linarith : 0 ≤ 2 * (T b + 1))]
    _ ≤ exp 1 * exp (2 * (T b + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (1 : ℝ)]) (exp_pos _).le
    _ ≤ exp (3 * T b) := by rw [← exp_add, exp_le_exp]; linarith

theorem dyadic_le_exp (b : ℕ) : (2 : ℝ) ^ (-(5 * T b)) ≤ exp (-(3 * T b)) := by
  rw [rpow_def_of_pos zero_lt_two, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (show 3 / 5 ≤ log 2 by linarith [log_two_gt_d9])
    (T_pos b).le]

theorem η_gap (hb : 32 ≤ b) : 16 * η b < (2 : ℝ) ^ (-(5 * T b)) := by
  rw [η, show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← rpow_add zero_lt_two]
  exact rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [T_large hb])

theorem η_lt_s (hb : 32 ≤ b) : 16 * η b < s b := by
  refine (η_gap hb).trans_le ?_
  rw [s, ε_eq_inv_pow, inv_pow, ← pow_mul, ← rpow_natCast, ← rpow_neg zero_le_two]
  apply rpow_le_rpow_of_exponent_le one_le_two
  push_cast
  linarith only [T_gt hb, Nat.cast_nonneg (α := ℝ) b]

theorem η_lt_z₀ (hb : 32 ≤ b) : 16 * η b < z₀ b :=
  (η_gap hb).trans_le ((dyadic_le_exp b).trans (exp_le_z₀ hb))

theorem step_scale_lt (hb : 32 ≤ b) : 10 ^ 4 * (1 + Y b) * (2 : ℝ) ^ (-M b) < η b := by
  calc
    _ ≤ (2 : ℝ) ^ (15 : ℝ) * Y b * (2 : ℝ) ^ (-M b) := by
      apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos zero_lt_two _).le
      norm_num
      linarith only [one_le_Y b]
    _ < η b := by
      rw [η, Y, ← rpow_add zero_lt_two, ← rpow_add zero_lt_two]
      exact rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [M_gt hb, T_large hb])

theorem log_margins (hb : 32 ≤ b) (hσ : σ ∈ Icc (M b - 1) (2 * M b + 1)) :
    σ ∈ Ioo (M b * log 2) (5 * M b * log 2) ∧ stepSize σ ≤ (2 : ℝ) ^ (-M b) := by
  have hl := mul_lt_mul_of_pos_left log_two_gt_d9 (M_pos b)
  have hu := mul_lt_mul_of_pos_left log_two_lt_d9 (M_pos b)
  have h : 10 < M b := by linarith only [M_gt hb, T_large hb]
  rw [stepSize, rpow_def_of_pos zero_lt_two, exp_le_exp, mem_Ioo]
  exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, by linarith [hσ.1]⟩

theorem box_margins (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) :
    t ∈ Ioo (s b / 8 + s b / 4) (1 - s b / 8 - s b / 4) ∧
    k ∈ Icc (-1 + 2 * η b) (1 - 2 * η b) ∧ z ∈ Icc (2 * η b) (1 - 2 * η b) := by
  have hs := s_pos b
  have h : s b / 2 ≤ s b / (1 + s b) :=
    div_le_div_of_nonneg_left hs.le (by positivity) (by linarith [s_le_one b])
  have he : 1 / (1 + s b) = 1 - s b / (1 + s b) := by field_simp; ring
  rcases hp with ⟨⟨ht, ht'⟩, ⟨hk, hk'⟩, hz, hz'⟩
  rcases hx with ⟨_, ⟨ha, ha'⟩, ⟨hc, hc'⟩, hd, hd'⟩
  simp only [mem_Ioo, mem_Icc] at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [η_lt_s hb, η_lt_z₀ hb, η_pos b]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
