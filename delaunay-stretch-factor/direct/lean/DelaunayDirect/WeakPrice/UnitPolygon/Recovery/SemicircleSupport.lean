module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.Reflection

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

variable {b : ℕ} {p : Center} {V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

def 𝒩 (u v : ℝ) : ℝ := √(u ^ 2 + (max v 0) ^ 2)

def E_f (f : Center → ℝ) (V : ℝ) (p : Center) : ℝ :=
  max (𝒩 (ℓ p.1 * p.2.2 * fderiv ℝ f p (0, 0, 1)) (B_f f p) - ℓ p.1 * p.2.2 * V) 0

@[simp] theorem 𝒩_neg_left (u v : ℝ) : 𝒩 (-u) v = 𝒩 u v := by
  simp only [𝒩, neg_sq]

theorem 𝒩_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    𝒩 (a * u) (a * v) = a * 𝒩 u v := by
  have hm : a * max v 0 = max (a * v) 0 := by rw [mul_max_of_nonneg _ _ ha, mul_zero]
  rw [𝒩, ← hm, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha, 𝒩]

theorem semicircle_dot_le {l₁ l₂ : ℝ} (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (hl₂ : 0 ≤ l₂)
    (u v : ℝ) : l₁ * u + l₂ * v ≤ 𝒩 u v := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left v 0) hl₂)).trans ?_
  apply le_sqrt_of_sq_le
  calc
    _ ≤ (l₁ ^ 2 + l₂ ^ 2) * (u ^ 2 + (max v 0) ^ 2) := by
      nlinarith only [sq_nonneg (l₁ * max v 0 - l₂ * u)]
    _ = _ := by rw [hl, one_mul]

theorem exists_semicircle_dot_eq (u v : ℝ) :
    ∃ l₁ l₂ : ℝ, l₁ ^ 2 + l₂ ^ 2 = 1 ∧ 0 ≤ l₂ ∧ l₁ * u + l₂ * v = 𝒩 u v := by
  rcases le_or_gt v 0 with hv | hv
  · rw [𝒩, max_eq_right hv, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    rcases le_total 0 u with hu | hu
    · exact ⟨1, 0, by norm_num, le_rfl, by simp [abs_of_nonneg hu]⟩
    · exact ⟨-1, 0, by norm_num, le_rfl, by simp [abs_of_nonpos hu]⟩
  let r := √(u ^ 2 + v ^ 2)
  have hr : 0 < r := by unfold r; positivity
  have hr₂ : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨u / r, v / r, ?_, div_nonneg hv.le hr.le, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← hr₂, div_self (pow_ne_zero _ hr.ne')]
  · rw [𝒩, max_eq_left hv.le]
    change u / r * u + v / r * v = r
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hr₂, sq,
      mul_div_cancel_right₀ _ hr.ne']

theorem 𝒩_le_iff {u v a : ℝ} : 𝒩 u v ≤ a ↔
    ∀ l₁ l₂ : ℝ, l₁ ^ 2 + l₂ ^ 2 = 1 → 0 ≤ l₂ → l₁ * u + l₂ * v ≤ a := by
  refine ⟨fun h _ _ hl hl₂ => (semicircle_dot_le hl hl₂ u v).trans h, fun h => ?_⟩
  obtain ⟨l₁, l₂, hl, hl₂, he⟩ := exists_semicircle_dot_eq u v
  exact he.ge.trans (h l₁ l₂ hl hl₂)

theorem 𝒩_le_of_truncated_tests {x d A δ L : ℝ} (hx : x ∈ Icc 0 1) (hV : V ≤ 2)
    (hL : 0 < L) (hδ : 0 ≤ δ) (hd : |d| ≤ V)
    (htest : ∀ y : ℝ, |y| ≤ L → A + y * d ≤ V * √(y ^ 2 + x ^ 2) + δ) :
    𝒩 (x * d) A ≤ x * V + (δ + 2 / L) := by
  rw [𝒩_le_iff]
  intro l₁ l₂ hl hl₂
  have hl₁ : |l₁| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by linarith only [hl, sq_nonneg l₂])
  have hl₂' : l₂ ≤ 1 := by linarith only [hl, sq_nonneg l₁, sq_nonneg (l₂ - 1)]
  have herr := mul_le_of_le_one_left hδ hl₂'
  rcases le_or_gt (1 / L) l₂ with h | h
  · have hl₂p := (one_div_pos.mpr hL).trans_le h
    let y := x * l₁ / l₂
    have hy : |y| ≤ L := by
      unfold y
      rw [abs_div, abs_mul, abs_of_nonneg hx.1, abs_of_pos hl₂p, div_le_iff₀ hl₂p]
      exact (mul_le_of_le_one_right hx.1 hl₁).trans (hx.2.trans ((div_le_iff₀' hL).mp h))
    have he : l₂ * y = x * l₁ := mul_div_cancel₀ _ hl₂p.ne'
    have ht : l₂ * √(y ^ 2 + x ^ 2) = x := by
      apply (sq_eq_sq₀ (mul_nonneg hl₂ (sqrt_nonneg _)) hx.1).mp
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, ← mul_pow, he, mul_pow,
        mul_comm (l₂ ^ 2), ← mul_add, hl, mul_one]
    calc
      _ = l₂ * (A + y * d) := by rw [mul_add, ← mul_assoc l₂ y, he]; ring
      _ ≤ l₂ * (V * √(y ^ 2 + x ^ 2) + δ) := mul_le_mul_of_nonneg_left (htest y hy) hl₂
      _ = x * V + l₂ * δ := by rw [mul_add, mul_left_comm, ht, mul_comm V]
      _ ≤ _ := add_le_add le_rfl (herr.trans (le_add_of_nonneg_right (by positivity)))
  · have ha := htest 0 (by simpa only [abs_zero] using hL.le)
    rw [zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq hx.1] at ha
    have ha' : A ≤ 2 + δ := ha.trans (add_le_add
      ((mul_le_mul_of_nonneg_right hV hx.1).trans (mul_le_of_le_one_right zero_le_two hx.2)) le_rfl)
    apply add_le_add
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (mul_nonneg hx.1 (abs_nonneg d)) hl₁).trans
        (mul_le_mul_of_nonneg_left hd hx.1)
    · refine (mul_le_mul_of_nonneg_left ha' hl₂).trans ?_
      rw [mul_add, add_comm, show (2 : ℝ) / L = 1 / L * 2 by ring]
      exact add_le_add herr (mul_le_mul_of_nonneg_right h.le zero_le_two)

theorem 𝒩_recoveredValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ recoveryBox b) :
    𝒩 (ℓ p.1 * p.2.2 * fderiv ℝ (recoveredValue b Q) p (0, 0, 1))
        (B_f (recoveredValue b Q) p) ≤
      ℓ p.1 * p.2.2 * V + (10 ^ 5 * (η b / s b + p.2.2 / M b) + 2 / Y b) := by
  have ht : p.1 ∈ Ioo 0 1 := (centerBox_subset_Ioo b (contractLabel_mapsTo hb hp)).1
  have hz := recoveryBox_z_mem_Icc hp
  have hx : ℓ p.1 * p.2.2 ∈ Icc 0 1 :=
    ⟨mul_nonneg (ℓ_pos ht).le hz.1, (mul_le_of_le_one_left hz.1 (ℓ_le_one _)).trans hz.2⟩
  exact 𝒩_le_of_truncated_tests hx hV (zero_lt_one.trans_le (one_le_Y b))
    (mul_nonneg (by norm_num) (add_nonneg (div_nonneg (η_pos b).le (s_pos b).le)
      (div_nonneg hz.1 (M_pos b).le))) (abs_fderiv_recoveredValue_z_le hq hb hV₀ hp)
    (fun _ hy => B_f_recoveredValue_le hq hb hV₀ hV hp hy)

theorem recoveryBox_z_pos (hp : p ∈ recoveryBox b) : 0 < p.2.2 :=
  (show 0 < z₀ b by unfold z₀; positivity).trans_le hp.2.2.1

theorem recoveryBox_inv_z_le (hb : 32 ≤ b) (hp : p ∈ recoveryBox b) :
    p.2.2⁻¹ ≤ (2 : ℝ) ^ (5 * T b) := by
  have h := ((dyadic_le_exp b).trans (exp_le_z₀ hb)).trans hp.2.2.1
  rw [rpow_neg zero_le_two] at h
  exact (inv_le_comm₀ (by positivity) (recoveryBox_z_pos hp)).mp h

theorem E_f_recoveredValue_div_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ recoveryBox b) :
    E_f (recoveredValue b Q) V p / p.2.2 ≤
      10 ^ 5 / M b + (10 ^ 5 * η b / s b + 2 / Y b) * (2 : ℝ) ^ (5 * T b) := by
  have hz := recoveryBox_z_pos hp
  have hη := η_pos b
  have hs := s_pos b
  have hm := M_pos b
  have hy := zero_lt_one.trans_le (one_le_Y b)
  have he : E_f (recoveredValue b Q) V p ≤ 10 ^ 5 * (η b / s b + p.2.2 / M b) + 2 / Y b :=
    max_le (sub_le_iff_le_add'.mpr (𝒩_recoveredValue_le hq hb hV₀ hV hp)) (by positivity)
  calc
    _ ≤ (10 ^ 5 * (η b / s b + p.2.2 / M b) + 2 / Y b) / p.2.2 :=
      div_le_div_of_nonneg_right he hz.le
    _ = 10 ^ 5 / M b + (10 ^ 5 * η b / s b + 2 / Y b) * p.2.2⁻¹ := by
      rw [div_eq_iff hz.ne', add_mul, mul_assoc _ _ p.2.2, inv_mul_cancel₀ hz.ne', mul_one]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (recoveryBox_inv_z_le hb hp)
      (by positivity))

theorem inv_s_le_rpow_T (hb : 32 ≤ b) : (s b)⁻¹ ≤ (2 : ℝ) ^ T b := by
  rw [s, ε_eq_inv_pow, inv_pow, inv_inv, ← pow_mul, ← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le one_le_two
  push_cast
  linarith only [T_gt hb, Nat.cast_nonneg (α := ℝ) b]

theorem semicircle_endpoint_error_le_dyadic (hb : 32 ≤ b) :
    (10 ^ 5 * η b / s b + 2 / Y b) * (2 : ℝ) ^ (5 * T b) ≤
      10 ^ 5 * (2 : ℝ) ^ (-(94 * T b)) + 2 ^ (1 - 15 * T b) := by
  have hη := η_pos b
  have hY : 2 / Y b = (2 : ℝ) ^ (1 - 20 * T b) := by rw [rpow_sub zero_lt_two, rpow_one, Y]
  rw [div_eq_mul_inv, hY]
  calc
    _ ≤ (10 ^ 5 * η b * (2 : ℝ) ^ T b + 2 ^ (1 - 20 * T b)) * (2 : ℝ) ^ (5 * T b) := by
      gcongr
      exact inv_s_le_rpow_T hb
    _ = _ := by
      rw [η, add_mul, mul_assoc, mul_assoc, ← rpow_add zero_lt_two, ← rpow_add zero_lt_two,
        ← rpow_add zero_lt_two]
      ring_nf

theorem semicircle_dyadic_error_lt (hb : 32 ≤ b) :
    10 ^ 5 * (2 : ℝ) ^ (-(94 * T b)) + 2 ^ (1 - 15 * T b) < ε b ^ 9 / 2 := by
  have h₁ : 10 ^ 5 * (2 : ℝ) ^ (-(94 * T b)) ≤ 2 ^ (1 - 15 * T b) := by
    have hc : (10 : ℝ) ^ 5 ≤ 2 ^ (17 : ℝ) := by norm_num
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [← rpow_add zero_lt_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by linarith only [T_large hb])
  have h₂ : (2 : ℝ) ^ (1 - 15 * T b) < ε b ^ 9 / 4 := by
    rw [ε_eq_inv_pow, inv_pow, ← pow_mul, ← rpow_natCast, ← rpow_neg zero_le_two,
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_sub zero_lt_two]
    apply rpow_lt_rpow_of_exponent_lt one_lt_two
    push_cast
    linarith only [T_gt hb, T_large hb]
  linarith only [h₁, h₂]

theorem semicircle_error_le (hb : 32 ≤ b) :
    10 ^ 5 / M b + (10 ^ 5 * η b / s b + 2 / Y b) * (2 : ℝ) ^ (5 * T b) ≤ ε b ^ 9 := by
  have hε : 10 ^ 5 * ε b < 1 / 2 := by
    rw [ε_eq_inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith only [pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hb]
  have hm : 10 ^ 5 / M b < ε b ^ 9 / 2 := by
    rw [M, inv_pow, div_inv_eq_mul, pow_succ (ε b) 9]
    linarith only [mul_lt_mul_of_pos_right hε (pow_pos (ε_pos b) 9)]
  have he := (semicircle_endpoint_error_le_dyadic hb).trans_lt (semicircle_dyadic_error_lt hb)
  linarith only [hm, he]

theorem E_f_recoveredValue_div_le_ε_pow_nine (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ recoveryBox b) :
    E_f (recoveredValue b Q) V p / p.2.2 ≤ ε b ^ 9 :=
  (E_f_recoveredValue_div_le hq hb hV₀ hV hp).trans (semicircle_error_le hb)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
