module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.NormalizedExcess

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

variable {b : ℕ} {V τ w : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p : StripPoint}

theorem stripX_mem_Icc (hw : w ∈ Icc (s b) 1) : stripX w ∈ Icc 0 1 := by
  have hw₀ := (s_pos b).trans_le hw.1
  rw [stripX, mem_Icc, div_le_one₀ (by positivity)]
  exact ⟨by positivity, by linarith only [sq_nonneg (1 - w)]⟩

theorem stripC_mem_Icc (hw : w ∈ Icc (s b) 1) : stripC w ∈ Icc 0 1 := by
  have hw₂ : w ^ 2 ≤ 1 := pow_le_one₀ ((s_pos b).le.trans hw.1) hw.2
  rw [stripC, mem_Icc, div_le_one₀ (by positivity)]
  exact ⟨div_nonneg (sub_nonneg.mpr hw₂) (by positivity), by linarith only [sq_nonneg w]⟩

theorem s_sq_le_one_sub_stripC (hw : w ∈ Icc (s b) 1) : s b ^ 2 ≤ 1 - stripC w := by
  have hw₂ : w ^ 2 ≤ 1 := pow_le_one₀ ((s_pos b).le.trans hw.1) hw.2
  refine (pow_le_pow_left₀ (s_pos b).le hw.1 2).trans ?_
  rw [stripC, one_sub_div (by positivity), le_div_iff₀ (by positivity)]
  linarith only [mul_le_of_le_one_right (sq_nonneg w) hw₂]

theorem twenty_div_s_sq_lt_B (hb : 32 ≤ b) : 20 / s b ^ 2 < B b := by
  rw [s, B, ε_eq_inv_pow, inv_inv, inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul,
    show 5 * 2 = 10 by rfl, pow_succ' ((2 : ℝ) ^ b) 10]
  exact mul_lt_mul_of_pos_right ((by norm_num : (20 : ℝ) < 2 ^ 5).trans_le
    (pow_le_pow_right₀ one_le_two (by omega : 5 ≤ b))) (by positivity)

theorem abs_fderiv_normalizedValue_u_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) :
    |fderiv ℝ (normalizedValue b Q) p (0, 0, 1)| ≤ 9 := by
  have hv := (abs_rowV_normalizedValue_le hq hb hV₀ hp).trans hV
  have hrP : |tanh p.2.2 * normalizedValue b Q p| ≤ 3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_lt_one _).le).trans
      (abs_normalizedValue_le_three hq hb hV₀ hV hp)
  simp only [rowV, valueSlopes] at hv
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv, abs_le.mp hrP, hp.2.1.1, hp.2.1.2]

theorem rowC_normalizedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    rowC τ p.1 (stripC p.1) p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p) ≤
      stripX p.1 * V + ε b ^ 9 := by
  have h := (le_max_left _ _).trans (normalizedExcess_le hq hb hV₀ hV hp hτ)
  have h' := 𝒩_le_iff.mp (sub_le_iff_le_add'.mp h) 0 1 (by norm_num) zero_le_one
  simpa only [zero_mul, one_mul, zero_add] using h'

private theorem weighted_slopes_le_of_rowC {k r c A : ℝ} {D : RowData}
    (hτ : |τ| = 1) (hr : |r| ≤ 1) (hc : c ∈ Icc 0 1)
    (hP : |D.1| ≤ 3) (hv : |rowV k r D| ≤ 2) (hA : A ≤ 3)
    (hC : rowC τ w c k r D ≤ A) :
    (1 + τ * r) * ((k * c - τ) * D.2.2.1 - w * D.2.1) ≤ 10 := by
  have ht : |1 + τ * r| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, hτ, one_mul]
    linarith only [hr]
  have h₁ : (1 + τ * r) * c * D.1 ≤ 2 * 3 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hc.1]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hc.2).trans ht)
      hP (abs_nonneg _) zero_le_two
  have h₂ : τ * c * rowV k r D ≤ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, hτ, one_mul, abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hv
  calc
    _ ≤ A - 1 + (1 + τ * r) * c * D.1 + τ * c * rowV k r D := by
      unfold rowC rowG at hC
      linarith only [hC]
    _ ≤ 10 := by linarith only [hA, h₁, h₂]

theorem normalizedValue_weighted_slopes_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    (1 + τ * tanh p.2.2) *
      ((p.2.1 * stripC p.1 - τ) * fderiv ℝ (normalizedValue b Q) p (0, 1, 0) -
        p.1 * fderiv ℝ (normalizedValue b Q) p (1, 0, 0)) ≤ 10 := by
  have hx := stripX_mem_Icc hp.1
  have hxV := (mul_le_mul_of_nonneg_left hV hx.1).trans (mul_le_of_le_one_left zero_le_two hx.2)
  exact weighted_slopes_le_of_rowC hτ (abs_tanh_lt_one _).le (stripC_mem_Icc hp.1)
    (abs_normalizedValue_le_three hq hb hV₀ hV hp)
    ((abs_rowV_normalizedValue_le hq hb hV₀ hp).trans hV)
    (by linarith only [hxV, pow_le_one₀ (ε_pos b).le (ε_le_one b) (n := 9)])
    (rowC_normalizedValue_le hq hb hV₀ hV hp hτ)

private theorem le_of_one_add_mul_le {a t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (h : (1 + t) * a ≤ C) : a ≤ C :=
  le_of_mul_le_mul_left (h.trans (le_mul_of_one_le_left hC (le_add_of_nonneg_right ht)))
    (by positivity)

theorem signed_fderiv_normalizedValue_k_le_one (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) (ht : 0 ≤ τ * tanh p.2.2) :
    τ * fderiv ℝ (normalizedValue b Q) p (0, 1, 0) ≤ 1 := by
  have hg := rowG_normalizedValue_nonneg hq hb hp hτ
  rw [rowG, sub_nonneg, mul_comm τ, mul_assoc] at hg
  exact le_of_one_add_mul_le ht zero_le_one hg

private theorem strip_slope_bounds {k W K : ℝ} (hw : w ∈ Icc (s b) 1) (hk : |k| ≤ 1)
    (hτ : |τ| = 1) (hW : W ≤ 0) (hK : τ * K ≤ 1)
    (hrow : (k * stripC w - τ) * K - w * W ≤ 10) :
    |W| ≤ 12 / s b ∧ |K| ≤ 10 / s b ^ 2 := by
  have hc := stripC_mem_Icc hw
  have hprod : |k * stripC w * K| ≤ stripC w * |K| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc.1 hk) (abs_nonneg _)
  have hsign : |τ * K| = |K| := by rw [abs_mul, hτ, one_mul]
  have hwW : s b * |W| ≤ -(w * W) := by
    refine (mul_le_mul_of_nonneg_right hw.1 (abs_nonneg W)).trans_eq ?_
    rw [abs_of_nonpos hW, mul_neg]
  rw [le_div_iff₀' (s_pos b), le_div_iff₀' (pow_pos (s_pos b) 2)]
  rcases lt_or_ge (τ * K) 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hsign
    have hlabel : s b ^ 2 * |K| ≤ (k * stripC w - τ) * K := by
      refine (mul_le_mul_of_nonneg_right (s_sq_le_one_sub_stripC hw) (abs_nonneg K)).trans ?_
      linarith only [(abs_le.mp hprod).1, hsign]
    have hsum : s b ^ 2 * |K| + s b * |W| ≤ 10 := by
      linarith only [hrow, hlabel, hwW]
    exact ⟨by linarith only [hsum, mul_nonneg (sq_nonneg (s b)) (abs_nonneg K)],
      by linarith only [hsum, mul_nonneg (s_pos b).le (abs_nonneg W)]⟩
  · rw [abs_of_nonneg hnonneg] at hsign
    have hK' := hsign.ge.trans hK
    have hlabel : -2 ≤ (k * stripC w - τ) * K := by
      have hcK := (mul_le_of_le_one_left (abs_nonneg K) hc.2).trans hK'
      linarith only [(abs_le.mp hprod).1, hcK, hK]
    exact ⟨by linarith only [hrow, hlabel, hwW],
      (mul_le_of_le_one_left (abs_nonneg K) (pow_le_one₀ (s_pos b).le (s_le_one b))).trans
        (hK'.trans (by norm_num))⟩

theorem abs_fderiv_normalizedValue_wk_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) :
    |fderiv ℝ (normalizedValue b Q) p (1, 0, 0)| ≤ 12 / s b ∧
    |fderiv ℝ (normalizedValue b Q) p (0, 1, 0)| ≤ 10 / s b ^ 2 := by
  obtain ⟨τ, hτ, hnear⟩ := exists_sign_mul_eq_abs (tanh p.2.2)
  have ht := (abs_nonneg _).trans_eq hnear.symm
  exact strip_slope_bounds hp.1 (abs_le.mpr hp.2.1) hτ
    (fderiv_normalizedValue_w_nonpos hq hb hp)
    (signed_fderiv_normalizedValue_k_le_one hq hb hp hτ ht)
    (le_of_one_add_mul_le ht (by norm_num) (normalizedValue_weighted_slopes_le hq hb hV₀ hV hp hτ))

theorem norm_valueSlopes_normalizedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) :
    ‖valueSlopes (normalizedValue b Q) p‖ ≤ 20 / s b ^ 2 := by
  have hs := s_pos b
  have hs₂ : s b ^ 2 ≤ s b := by rw [sq]; exact mul_le_of_le_one_right hs.le (s_le_one b)
  have h20 : 20 ≤ 20 / s b ^ 2 := le_div_self (by norm_num) (pow_pos hs _) (hs₂.trans (s_le_one b))
  obtain ⟨hw, hk⟩ := abs_fderiv_normalizedValue_wk_le hq hb hV₀ hV hp
  have hu := abs_fderiv_normalizedValue_u_le hq hb hV₀ hV hp
  have hP := abs_normalizedValue_le_three hq hb hV₀ hV hp
  simp only [valueSlopes, norm_prod_le_iff, Real.norm_eq_abs]
  refine ⟨hP.trans (by linarith only [h20]), hw.trans ?_, hk.trans ?_,
    hu.trans (by linarith only [h20])⟩
  · exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs _) hs₂).trans
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  · exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem norm_valueSlopes_normalizedValue_lt_B (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) :
    ‖valueSlopes (normalizedValue b Q) p‖ < B b :=
  (norm_valueSlopes_normalizedValue_le hq hb hV₀ hV hp).trans_lt (twenty_div_s_sq_lt_B hb)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
