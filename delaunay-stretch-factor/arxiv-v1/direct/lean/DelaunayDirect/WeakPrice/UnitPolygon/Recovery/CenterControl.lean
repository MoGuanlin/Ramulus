module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.PairingErrors

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

variable {b : ℕ} {p : Center} {t k z V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem s_div_four_le_w₀ (ht : t ∈ Icc (s b / (1 + s b)) (1 / (1 + s b))) :
    s b / 4 ≤ w₀ t := by
  have hs := s_pos b
  have hd : 0 < 1 + s b := by positivity
  have h : s b / 2 ≤ s b / (1 + s b) :=
    div_le_div_of_nonneg_left hs.le hd (by linarith only [s_le_one b])
  have hl := h.trans ht.1
  have hr : s b / 2 ≤ 1 - t := by
    refine le_trans ?_ (sub_le_sub_left ht.2 1)
    rwa [one_sub_div hd.ne', add_sub_cancel_left]
  unfold w₀
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),
    mul_le_of_le_one_right hs.le (s_le_one b)]

theorem s_div_eight_le_w₀_sub_η (hb : 32 ≤ b)
    (ht : t ∈ Icc (s b / (1 + s b)) (1 / (1 + s b))) :
    s b / 8 ≤ w₀ t - η b := by
  linarith only [s_div_four_le_w₀ ht, η_lt_s hb, s_pos b]

theorem η_lt_one_div_128 (hb : 32 ≤ b) : η b < 1 / 128 := by
  rw [η, show (1 : ℝ) / 128 = 2 ^ (-(7 : ℝ)) by norm_num]
  exact rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [T_large hb])

private theorem center_additive_error_le_one (hb : 32 ≤ b) (hz : z ≤ 1) :
    10 * z / M b + 34 * η b ≤ 1 := by
  have h : 10 * z / M b ≤ 1 / 2 :=
    (div_le_iff₀ (M_pos b)).mpr (by linarith only [hz, M_gt hb, T_large hb])
  linarith only [h, η_lt_one_div_128 hb]

theorem one_sub_c₀_mul_mem_Icc (t : ℝ) (hk : |k| ≤ 1) :
    1 - c₀ t * k ∈ Icc 0 2 := by
  have h : |c₀ t * k| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_c₀_le_one t)).trans hk
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

theorem mul_abs_ℓ_mul_le_two (hV : V ≤ 2) (t : ℝ) (hz : z ∈ Icc 0 1) :
    V * |ℓ t * z| ≤ 2 := by
  refine (mul_le_mul_of_nonneg_right hV (abs_nonneg _)).trans
    (mul_le_of_le_one_right zero_le_two ?_)
  rw [abs_mul, abs_of_nonneg hz.1]
  exact (mul_le_of_le_one_left hz.1 (abs_ℓ_le_one t)).trans hz.2

theorem smoothedValue_nonangular_bounds (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) :
    |c₀ p.1 * smoothedValue b Q p| ≤ 2 ∧
    |(1 - c₀ p.1 * p.2.1) * fderiv ℝ (smoothedValue b Q) p (0, 1, 0)| ≤ 2 ∧
    |-(c₀ p.1 * p.2.2) * fderiv ℝ (smoothedValue b Q) p (0, 0, 1)| ≤ 2 := by
  have hm := centerBox_subset_Ioo b hp
  have hz := Ioo_subset_Icc_self hm.2.2
  have hk := one_sub_c₀_mul_mem_Icc p.1 (abs_le.mpr (Ioo_subset_Icc_self hm.2.1))
  have hd := fderiv_smoothedValue_k_mem_Icc hq hb hp
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    calc
      _ ≤ |smoothedValue b Q p| := mul_le_of_le_one_left (abs_nonneg _) (abs_c₀_le_one _)
      _ ≤ V * p.2.2 := abs_smoothedValue_le hq hb hp
      _ ≤ 2 * p.2.2 := mul_le_mul_of_nonneg_right hV hz.1
      _ ≤ 2 := mul_le_of_le_one_right zero_le_two hz.2
  · rw [abs_mul, abs_of_nonneg hk.1, abs_of_nonneg hd.1]
    exact (mul_le_of_le_one_right hk.1 hd.2).trans hk.2
  · rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hz.1]
    have hc : |c₀ p.1| * p.2.2 ≤ 1 :=
      (mul_le_of_le_one_left hz.1 (abs_c₀_le_one _)).trans hz.2
    calc
      _ ≤ |fderiv ℝ (smoothedValue b Q) p (0, 0, 1)| :=
        mul_le_of_le_one_left (abs_nonneg _) hc
      _ ≤ V := abs_fderiv_smoothedValue_z_le hq hb hp
      _ ≤ 2 := hV

theorem w₀_sub_η_mul_fderiv_smoothedValue_t_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) :
    (w₀ p.1 - η b) * fderiv ℝ (smoothedValue b Q) p (1, 0, 0) ≤ 9 := by
  have hy : |(0 : ℝ)| ≤ Y b := abs_zero.trans_le (zero_le_one.trans (one_le_Y b))
  have h := B_f_smoothedValue_le_with_t_error hq hb hV hp hy
  rw [B_f_add_mul_fderiv_z, zero_sub, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq_eq_abs] at h
  have hz := Ioo_subset_Icc_self (centerBox_subset_Ioo b hp).2.2
  obtain ⟨hf, hk, hd⟩ := smoothedValue_nonangular_bounds hq hb hV hp
  linarith only [h, (abs_le.mp hf).1, (abs_le.mp hk).1, (abs_le.mp hd).1,
    mul_abs_ℓ_mul_le_two hV p.1 hz, center_additive_error_le_one hb hz.2]

theorem fderiv_smoothedValue_t_mem_Icc (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) :
    fderiv ℝ (smoothedValue b Q) p (1, 0, 0) ∈ Icc 0 (100 / s b) := by
  have h₀ := fderiv_smoothedValue_t_nonneg hq hb hp
  have h := (mul_le_mul_of_nonneg_right (s_div_eight_le_w₀_sub_η hb hp.1) h₀).trans
    (w₀_sub_η_mul_fderiv_smoothedValue_t_le hq hb hV hp)
  exact ⟨h₀, (le_div_iff₀ (s_pos b)).mpr (by linarith only [h])⟩

private theorem center_error_le {a : ℝ} (hz : 0 ≤ z) (ha : a ≤ 100 / s b) :
    10 * z / M b + 34 * η b + η b * a ≤ 10 ^ 4 * (η b / s b + z / M b) := by
  have hη := le_div_self (η_pos b).le (s_pos b) (s_le_one b)
  have h := mul_le_mul_of_nonneg_left ha (η_pos b).le
  rw [← mul_div_assoc, mul_comm (η b) 100, mul_div_assoc] at h
  rw [mul_div_assoc]
  linarith only [hη, h, η_pos b, div_nonneg hz (M_pos b).le]

theorem B_f_smoothedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ centerBox b) {y : ℝ} (hy : |y| ≤ Y b) :
    B_f (smoothedValue b Q) p + y * fderiv ℝ (smoothedValue b Q) p (0, 0, 1) ≤
      V * √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) + 10 ^ 4 * (η b / s b + p.2.2 / M b) := by
  have hz := (centerBox_subset_Ioo b hp).2.2.1.le
  have ht := (fderiv_smoothedValue_t_mem_Icc hq hb hV hp).2
  linarith only [B_f_smoothedValue_le_with_t_error hq hb hV hp hy, center_error_le hz ht]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
