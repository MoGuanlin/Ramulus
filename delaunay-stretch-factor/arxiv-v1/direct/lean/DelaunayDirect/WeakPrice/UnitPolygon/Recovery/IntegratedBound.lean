module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.TaylorRemainder

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function MeasureTheory

variable {b : ℕ} {p : Center} {σ y V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem exp_two_mul_M_div_H₀_le (b : ℕ) :
    exp (2 * M b) / H₀ b ≤ (2 : ℝ) ^ (-M b) := by
  have hl : 1 / 2 ≤ log 2 := by linarith only [one_sub_inv_le_log_of_pos zero_lt_two]
  rw [div_le_iff₀ (H₀_pos b), H₀, R, ← rpow_mul_natCast zero_le_two,
    ← rpow_add zero_lt_two, rpow_def_of_pos zero_lt_two, exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hl (M_pos b).le, M_pos b]

theorem travel_error_le (hV : V ≤ 2) (hy : |y| ≤ Y b)
    (hh : stepSize σ ≤ (2 : ℝ) ^ (-M b)) :
    V * (2 * stepSize σ * (1 + |y|)) ≤ 4 * (1 + Y b) * (2 : ℝ) ^ (-M b) := by
  have hs := stepSize_pos σ
  calc
    _ ≤ 2 * (2 * (2 : ℝ) ^ (-M b) * (1 + Y b)) := by gcongr
    _ = _ := by ring

theorem travelBound_add_horizon_le (hb : 32 ≤ b) (hV : V ≤ 2) (hy : |y| ≤ Y b)
    {x : State} (hx : x ∈ support (Ψ b p)) :
    V * travelBound y x.1 x.2.1 x.2.2.2 + 4 * exp x.1 / H₀ b ≤
      V * √(y ^ 2 + (ℓ x.2.1 * x.2.2.2) ^ 2) +
        (4 * (1 + Y b) * (2 : ℝ) ^ (-M b) + 4 * (2 : ℝ) ^ (-M b)) := by
  have hbox := Ψ_support hx
  have hh := (log_margins hb (testBox_subset_enlargedBox hbox).1).2
  have he : exp x.1 / H₀ b ≤ (2 : ℝ) ^ (-M b) :=
    (div_le_div_of_nonneg_right (exp_le_exp.mpr hbox.1.2) (H₀_pos b).le).trans
      (exp_two_mul_M_div_H₀_le b)
  rw [travelBound, mul_add, add_assoc, mul_div_assoc]
  exact add_le_add le_rfl (add_le_add (travel_error_le hV hy hh)
    (mul_le_mul_of_nonneg_left he (by norm_num)))

theorem integral_mul_Ψ_le_of_support {F G : State → ℝ} {a C : ℝ}
    (hF : Integrable (fun x => F x * Ψ b p x))
    (hG : Integrable (fun x => G x * Ψ b p x))
    (h : ∀ x ∈ support (Ψ b p), F x ≤ a * G x + C) :
    (∫ x, F x * Ψ b p x) ≤ a * (∫ x, G x * Ψ b p x) + C := by
  have hc := (integrable_of_integral_eq_one (integral_Ψ b p)).const_mul C
  calc
    _ ≤ ∫ x, a * (G x * Ψ b p x) + C * Ψ b p x := by
      apply integral_mono hF ((hG.const_mul a).fun_add hc)
      intro x
      by_cases hx : Ψ b p x = 0
      · simp only [hx, mul_zero, add_zero, le_refl]
      simpa only [add_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right (h x hx) (Ψ_nonneg b p x)
    _ = _ := by
      rw [integral_add (hG.const_mul a) hc, integral_const_mul, integral_const_mul,
        integral_Ψ, mul_one]

theorem integrable_weighted_travel_norm (b : ℕ) (p : Center) (y : ℝ) :
    Integrable (fun x : State => √(y ^ 2 + (ℓ x.2.1 * x.2.2.2) ^ 2) * Ψ b p x) := by
  apply integrable_mul_Ψ
  apply ContinuousOn.integrableOn_compact (isCompact_enlargedBox b p)
  apply Continuous.continuousOn
  unfold ℓ w₀ lam
  fun_prop (disch := intro x; exact (lam_pos _).ne')

theorem integral_weighted_travelBound_le (hb : 32 ≤ b) (hV : V ≤ 2)
    (hy : |y| ≤ Y b) (p : Center) :
    (∫ x : State, (V * travelBound y x.1 x.2.1 x.2.2.2 + 4 * exp x.1 / H₀ b) * Ψ b p x) ≤
      V * (∫ x : State, √(y ^ 2 + (ℓ x.2.1 * x.2.2.2) ^ 2) * Ψ b p x) +
        (4 * (1 + Y b) * (2 : ℝ) ^ (-M b) + 4 * (2 : ℝ) ^ (-M b)) :=
  integral_mul_Ψ_le_of_support (integrable_weighted_travelBound b p V y)
    (integrable_weighted_travel_norm b p y) (fun _ hx => travelBound_add_horizon_le hb hV hy hx)

theorem integrated_errors_le (b : ℕ) :
    (4 * (1 + Y b) * (2 : ℝ) ^ (-M b) + 4 * (2 : ℝ) ^ (-M b)) +
        8 * 10 ^ 22 * (2 : ℝ) ^ (-M b) * (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5 ≤
      10 ^ 30 * (2 : ℝ) ^ (-M b) * (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5 := by
  have hY : 1 ≤ 1 + Y b := by linarith only [one_le_Y b]
  have h : 1 + Y b ≤ (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5 :=
    (le_self_pow₀ hY (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_inv_η b)))
  have hd : 0 ≤ (2 : ℝ) ^ (-M b) := by positivity
  linarith only [hd, mul_le_mul_of_nonneg_right hY hd, mul_le_mul_of_nonneg_right h hd]

theorem integrated_error_le_dyadic (b : ℕ) :
    10 ^ 30 * (2 : ℝ) ^ (-M b) * (1 + Y b) ^ 2 * (η b)⁻¹ ^ 5 ≤
      (2 : ℝ) ^ (102 - M b + 540 * T b) := by
  have hc : (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ (100 : ℝ) := by norm_num
  have hy : 1 + Y b ≤ (2 : ℝ) ^ (1 + 20 * T b) := by
    rw [rpow_add zero_lt_two, rpow_one, ← Y]
    linarith only [one_le_Y b]
  have hY := one_le_Y b
  have hη := η_pos b
  calc
    _ ≤ (2 : ℝ) ^ (100 : ℝ) * (2 : ℝ) ^ (-M b) *
          ((2 : ℝ) ^ (1 + 20 * T b)) ^ 2 * (η b)⁻¹ ^ 5 := by gcongr
    _ = _ := by
      rw [η, rpow_neg zero_le_two (100 * T b), inv_inv,
        ← rpow_mul_natCast zero_le_two, ← rpow_mul_natCast zero_le_two,
        ← rpow_add zero_lt_two, ← rpow_add zero_lt_two, ← rpow_add zero_lt_two]
      congr 1
      push_cast
      ring

theorem dyadic_error_lt_η_sq (hb : 32 ≤ b) :
    (2 : ℝ) ^ (102 - M b + 540 * T b) < η b ^ 2 := by
  rw [η, ← rpow_mul_natCast zero_le_two]
  apply rpow_lt_rpow_of_exponent_lt one_lt_two
  push_cast
  linarith only [M_gt hb, T_large hb]

theorem integral_firstVariation_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    (∫ x, valueAt Q x * firstVariation b p y x) ≤
      V * (∫ x : State, √(y ^ 2 + (ℓ x.2.1 * x.2.2.2) ^ 2) * Ψ b p x) + η b ^ 2 := by
  refine (integral_firstVariation_le_travelBound_add hq hb hp hy).trans ?_
  refine (add_le_add (integral_weighted_travelBound_le hb hV hy p) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (((integrated_errors_le b).trans
    (integrated_error_le_dyadic b)).trans_lt (dyadic_error_lt_η_sq hb)).le

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
