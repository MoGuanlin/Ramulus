module

public import DelaunayDirect.WeakPrice.Repair.TruncatedBounds

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set

variable {A k r σ : ℝ}

def y (r : ℝ) : ℝ := 1 - |r|

theorem y_nonneg (hr : |r| ≤ 1) : 0 ≤ y r := sub_nonneg.mpr hr

theorem y_le_one (r : ℝ) : y r ≤ 1 := sub_le_self _ (abs_nonneg _)

theorem y_eq_of_sign (h : σ * r = |r|) : y r = 1 - σ * r := by rw [y, h]

namespace Level

variable (l : Level)

def S : ℝ := l.ε / 64
def ζ₁ : ℝ := l.s / 128
def μ : ℝ := l.ε * l.S / 128

def ζ (A r : ℝ) : ℝ := min (sin A) l.S * y r

def ζ₀ : ℝ := l.ζ₁ * (l.ζ₁ / (1 + l.ζ₁)) ^ (1 / l.μ)
def L : ℝ := 1 + log (1 / l.ζ₀)
def η : ℝ := 1 - tanh l.T

theorem sin_aₛ : sin l.aₛ = x l.s := by
  rw [(l.truncated_angle_coefficients (left_mem_Icc.mpr l.aₛ_lt_pi_div_two.le)).1, l.w_aₛ]

theorem s_le_x_s : l.s ≤ x l.s :=
  w_le_x ⟨l.s_pos.le, by linarith only [l.s_lt_half]⟩

theorem x_s_le_two_mul_s : x l.s ≤ 2 * l.s :=
  div_le_self (mul_pos two_pos l.s_pos).le (le_add_of_nonneg_right (sq_nonneg _))

theorem two_mul_s_lt_S : 2 * l.s < l.S := by
  have he : l.ε ^ 4 < 1 / 128 :=
    (pow_le_of_le_one l.ε_pos.le (by linarith only [l.ε_lt_half])
      (by decide : 4 ≠ 0)).trans_lt (l.ε_le.trans_lt (by norm_num))
  rw [s, pow_succ, S]
  linarith only [mul_lt_mul_of_pos_right he l.ε_pos]

theorem s_lt_S : l.s < l.S :=
  lt_trans (by linarith only [l.s_pos]) l.two_mul_s_lt_S

theorem S_pos : 0 < l.S := l.s_pos.trans l.s_lt_S

theorem S_lt_one : l.S < 1 := by
  rw [S]
  linarith only [l.ε_lt_half]

theorem μ_pos : 0 < l.μ := div_pos (mul_pos l.ε_pos l.S_pos) (by norm_num)

theorem μ_lt_one : l.μ < 1 := by
  rw [μ]
  linarith only [mul_le_of_le_one_right l.ε_pos.le l.S_lt_one.le, l.ε_lt_half]

theorem ζ₁_pos : 0 < l.ζ₁ := div_pos l.s_pos (by norm_num)

theorem ζ₁_lt_one : l.ζ₁ < 1 := by
  rw [ζ₁]
  linarith only [l.s_lt_half]

private theorem ratio_pos : 0 < l.ζ₁ / (1 + l.ζ₁) :=
  div_pos l.ζ₁_pos (add_pos one_pos l.ζ₁_pos)

theorem ζ₀_pos : 0 < l.ζ₀ := mul_pos l.ζ₁_pos (rpow_pos_of_pos l.ratio_pos _)

theorem ζ₀_le_ζ₁_sq : l.ζ₀ ≤ l.ζ₁ ^ 2 := by
  have h := div_le_self l.ζ₁_pos.le (le_add_of_nonneg_right l.ζ₁_pos.le)
  rw [ζ₀, sq]
  exact mul_le_mul_of_nonneg_left ((rpow_le_self_of_le_one l.ratio_pos.le
    (h.trans l.ζ₁_lt_one.le) (one_le_one_div l.μ_pos l.μ_lt_one.le)).trans h) l.ζ₁_pos.le

theorem ζ₀_lt_ζ₁ : l.ζ₀ < l.ζ₁ := by
  refine l.ζ₀_le_ζ₁_sq.trans_lt ?_
  rw [sq]
  exact mul_lt_of_lt_one_right l.ζ₁_pos l.ζ₁_lt_one

theorem one_le_L : 1 ≤ l.L :=
  le_add_of_nonneg_right (log_nonneg (one_le_one_div l.ζ₀_pos
    (l.ζ₀_lt_ζ₁.trans l.ζ₁_lt_one).le))

theorem log_one_div_ζ₁ : log (1 / l.ζ₁) = (5 * (l.b : ℝ) + 7) * log 2 := by
  rw [ζ₁, s, ε, one_div, inv_div, inv_pow, div_inv_eq_mul,
    show (128 : ℝ) = 2 ^ 7 by norm_num, log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  push_cast
  ring

theorem log_one_add_ζ₁_lt : log (1 + l.ζ₁) < log 2 :=
  log_lt_log (add_pos one_pos l.ζ₁_pos) (by linarith only [l.ζ₁_lt_one])

theorem L_eq : l.L = 1 + log (1 / l.ζ₁) +
    1 / l.μ * (log (1 / l.ζ₁) + log (1 + l.ζ₁)) := by
  rw [L, ζ₀, one_div, log_inv, log_mul l.ζ₁_pos.ne' (rpow_pos_of_pos l.ratio_pos _).ne',
    log_rpow l.ratio_pos, log_div l.ζ₁_pos.ne' (add_pos one_pos l.ζ₁_pos).ne']
  simp only [one_div, log_inv]
  ring

private theorem log_two_le_one : log 2 ≤ 1 := by
  exact (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)

theorem L_le : l.L ≤ (5 * (l.b : ℝ) + 8) * (1 + 1 / l.μ) := by
  have h : log (1 / l.ζ₁) ≤ 5 * (l.b : ℝ) + 7 := by
    rw [l.log_one_div_ζ₁]
    exact mul_le_of_le_one_right (by positivity) log_two_le_one
  rw [l.L_eq, mul_add _ 1, mul_one, mul_comm _ (1 / l.μ)]
  exact add_le_add (by linarith only [h]) (mul_le_mul_of_nonneg_left
    (by linarith only [h, l.log_one_add_ζ₁_lt, log_two_le_one]) (one_div_pos.mpr l.μ_pos).le)

theorem L_bound_lt_T : (5 * (l.b : ℝ) + 8) * (1 + 1 / l.μ) < l.T := by
  have growth : ∀ b : ℕ, 32 ≤ b → (5 * b + 8) * 8193 < 2 ^ b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ b hb ih =>
      rw [pow_succ]
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
      rw [Nat.mul_right_comm _ 8193 2]
      exact Nat.mul_le_mul_right _ (by omega)
  have hb : (5 * (l.b : ℝ) + 8) * 8193 < 2 ^ l.b := by exact_mod_cast growth l.b l.large
  have hμ : 1 / l.μ = 8192 * ((2 : ℝ) ^ l.b) ^ 2 := by
    rw [μ, S, ε]
    field_simp
    ring
  have h₁ : (1 : ℝ) ≤ (2 ^ l.b) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  calc
    _ ≤ (5 * (l.b : ℝ) + 8) * (8193 * (2 ^ l.b) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hμ, h₁]) (by positivity)
    _ < 2 ^ l.b * (2 ^ l.b) ^ 2 := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hb (by positivity)
    _ = l.T := by rw [T, ε, inv_pow, inv_inv]; ring

theorem L_lt_T : l.L < l.T := l.L_le.trans_lt l.L_bound_lt_T

theorem exp_neg_T_lt_ζ₀ : exp (-l.T) < l.ζ₀ := by
  have h := l.L_lt_T
  rw [L, one_div, log_inv] at h
  exact (lt_log_iff_exp_lt l.ζ₀_pos).mp (by linarith only [h])

theorem η_pos : 0 < l.η := sub_pos.mpr (tanh_lt_one l.T)

theorem η_le_two_mul_exp : l.η ≤ 2 * exp (-2 * l.T) := by
  have h := isSign_one.inv_sign_gap_tanh l.T
  rw [one_mul, one_mul] at h
  rw [η, ← inv_inv (1 - tanh l.T), h, inv_div, neg_mul, exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left zero_le_two (exp_pos _) (le_add_of_nonneg_left zero_le_one)

theorem exp_neg_T_lt_ε_div : exp (-l.T) < l.ε / 512 := by
  have hb : (32 : ℝ) ≤ l.b := by exact_mod_cast l.large
  have h : ((l.b + 9 : ℕ) : ℝ) * log 2 < l.T := by
    refine (mul_le_of_le_one_right (by positivity) log_two_le_one).trans_lt ?_
    push_cast
    linarith only [l.five_hundred_mul_b_lt_T, hb]
  refine (exp_lt_exp.mpr (neg_lt_neg h)).trans_eq ?_
  rw [exp_neg, exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2), pow_add, mul_inv,
    ε, div_eq_mul_inv]
  norm_num

theorem two_mul_exp_le : 2 * exp (-2 * l.T) ≤ l.ε * l.ζ₀ / 256 := by
  calc
    _ = 2 * (exp (-l.T) * exp (-l.T)) := by
      rw [← exp_add, show -l.T + -l.T = -2 * l.T by ring]
    _ ≤ 2 * (l.ε / 512 * l.ζ₀) := mul_le_mul_of_nonneg_left
      (mul_le_mul l.exp_neg_T_lt_ε_div.le l.exp_neg_T_lt_ζ₀.le (exp_pos _).le
        (div_nonneg l.ε_pos.le (by norm_num))) zero_le_two
    _ = _ := by ring

theorem η_le : l.η ≤ l.ε * l.ζ₀ / 256 := l.η_le_two_mul_exp.trans l.two_mul_exp_le

theorem η_lt_ζ₀ : l.η < l.ζ₀ := by
  refine l.η_le.trans_lt ?_
  rw [mul_div_right_comm]
  exact mul_lt_of_lt_one_left l.ζ₀_pos (by linarith only [l.ε_lt_half])

theorem ζ_neg (A r : ℝ) : l.ζ A (-r) = l.ζ A r := by rw [ζ, ζ, y, y, abs_neg]

theorem ζ_eq_zero_of_sign (A : ℝ) (hσ : IsSign σ) : l.ζ A σ = 0 := by
  rw [ζ, y, hσ.abs_eq_one, sub_self, mul_zero]

theorem s_le_min_sin_S (ha : A ∈ Icc l.aₛ (π / 2)) : l.s ≤ min (sin A) l.S := by
  rw [(l.truncated_angle_coefficients ha).1]
  exact le_min (l.s_le_x (l.w_mem ha)) l.s_lt_S.le

theorem ζ_le_S_mul_y (A : ℝ) (hr : |r| ≤ 1) : l.ζ A r ≤ l.S * y r :=
  mul_le_mul_of_nonneg_right (min_le_right _ _) (y_nonneg hr)

theorem ζ_le_y (A : ℝ) (hr : |r| ≤ 1) : l.ζ A r ≤ y r :=
  (l.ζ_le_S_mul_y A hr).trans (mul_le_of_le_one_left (y_nonneg hr) l.S_lt_one.le)

theorem abs_lt_tanh_of_ζ₀_le (hr : |r| ≤ 1) (hz : l.ζ₀ ≤ l.ζ A r) : |r| < tanh l.T := by
  have h := l.η_lt_ζ₀.trans_le (hz.trans (l.ζ_le_y A hr))
  rw [η, y] at h
  linarith only [h]

theorem mem_truncatedBox_of_ζ₀_le (ha : A ∈ Icc l.aₛ (π / 2)) (hk : |k| ≤ 1)
    (hr : |r| ≤ 1) (hz : l.ζ₀ ≤ l.ζ A r) : (A, k, r) ∈ l.truncatedBox :=
  ⟨ha, abs_le.mp hk, abs_le.mp (l.abs_lt_tanh_of_ζ₀_le hr hz).le⟩

theorem y_le_of_ζ_le_ζ₁ (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ≤ l.ζ₁) :
    y r ≤ 1 / 128 := by
  have hs := l.s_le_min_sin_S ha
  apply le_of_mul_le_mul_left _ (l.s_pos.trans_le hs)
  refine hz.trans ?_
  rw [ζ₁, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hs (by norm_num)

theorem ne_zero_of_ζ_le_ζ₁ (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ≤ l.ζ₁) : r ≠ 0 := by
  have h := l.y_le_of_ζ_le_ζ₁ ha hz
  rintro rfl
  norm_num [y] at h

theorem isSign_sign_of_ζ_le_ζ₁ (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ≤ l.ζ₁) :
    IsSign (SignType.sign r : ℝ) := by
  rcases (l.ne_zero_of_ζ_le_ζ₁ ha hz).lt_or_gt with h | h
  · rw [sign_neg h, SignType.coe_neg_one]
    exact isSign_neg_one
  · rw [sign_pos h, SignType.coe_one]
    exact isSign_one

end Level

end DelaunayDirect.WeakPrice.Repair
