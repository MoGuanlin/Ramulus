module

public import DelaunayDirect.WeakPrice.Repair.Coordinates

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set

variable {f : Reading} {W k U R τ p : ℝ} {J : Jet}

def normalizeJet (τ W k R : ℝ) (J : Jet) : Jet :=
  let y := (2 * J.val + (τ - R) * k) / d R
  ⟨y, -2 * t W ^ 2 * J.d₁ / d R, (τ * (1 - 2 * J.d₂) - R) / d R,
    -τ * J.d₃ - k + 2 * R * y⟩

theorem Input.P_signed (hf : Input f p) (hτ : IsSign τ) (hW : 0 < W) (hk : |k| ≤ 1) (U : ℝ) :
    P f W k U = (2 * f (t W) (-τ * k) (z (-τ * tanh U)) + (τ - tanh U) * k) / d (tanh U) := by
  unfold P H
  rcases hτ with rfl | rfl
  · simp only [neg_neg, one_mul]; ring
  · have hz : z (tanh U) ∈ Icc (0 : ℝ) 1 := by
      unfold z; constructor <;> linarith [neg_one_lt_tanh U, tanh_lt_one U]
    rw [hf.reverse _ (Ioo_subset_Icc_self (t_mem hW)) _ (abs_le.mp hk) _ hz,
      neg_one_mul, neg_one_mul, show z (-tanh U) = 1 - z (tanh U) by unfold z; ring]
    ring

theorem HasJet.normalize (hf : Input f p) (hτ : IsSign τ) (hW : 0 < W) (hk : |k| < 1)
    (h : HasJet f (t W) (-τ * k) (z (-τ * tanh U)) J) :
    HasJet (P f) W k U (normalizeJet τ W k (tanh U) J) := by
  have hd := (d_pos (abs_tanh_lt_one U)).ne'
  refine ⟨by rw [hf.P_signed hτ hW hk.le, h.value]; rfl, ?_, ?_, ?_⟩
  · have hw := ((h.first.comp W (hasDerivAt_t hW)).const_mul 2).add_const ((τ - tanh U) * k)
    refine ((hw.div_const (d (tanh U))).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [normalizeJet]; ring
    · filter_upwards [lt_mem_nhds hW] with y hy using hf.P_signed hτ hy hk.le U
  · have hl := hasDerivAt_id' k
    have hK := ((h.second.comp k (hl.const_mul (-τ))).const_mul 2).add
      (hl.const_mul (τ - tanh U))
    refine ((hK.div_const (d (tanh U))).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [normalizeJet]; ring
    · filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hk]
        with y hy using hf.P_signed hτ hW (le_of_lt hy) U
  · have hr := hasDerivAt_tanh U
    have hZ : HasDerivAt (fun y => z (-τ * tanh y)) (-τ * d (tanh U) / 2) U :=
      ((hr.const_mul (-τ)).const_add 1).div_const 2
    have hu := ((h.third.comp U hZ).const_mul 2).add ((hr.const_sub τ).mul_const k)
    refine ((hu.fun_div ((hr.pow 2).const_sub 1) hd).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (hf.P_signed hτ hW hk.le))
    simp only [normalizeJet, Function.comp_apply, Pi.add_apply, Pi.pow_apply, ← d.eq_def]
    rw [h.value]
    field_simp
    ring

theorem normalizeJet_transverse (hR : |R| < 1) (hτ : IsSign τ) (W k : ℝ) (J : Jet) :
    let Y := normalizeJet τ W k R J
    v k R Y = -τ * J.d₃ ∧ (1 - τ * R) * G τ R Y = 2 * J.d₂ := by
  have hd := (d_pos hR).ne'
  refine ⟨by simp only [v, normalizeJet]; ring, ?_⟩
  simp only [G, normalizeJet]
  rcases hτ with rfl | rfl <;> field_simp <;> unfold d <;> ring

theorem cone_scale {q : ℝ} (hq : 0 ≤ q) (a b : ℝ) :
    cone (q * a) (q * b) = q * cone a b := by
  have h : max (q * b) 0 = q * max b 0 := by rw [mul_max_of_nonneg _ _ hq, mul_zero]
  rw [cone, h, mul_pow, mul_pow, ← mul_add, sqrt_mul (sq_nonneg _), sqrt_sq hq, cone]

theorem Bf_normalize (hW : 0 < W) (hR : |R| < 1) (hτ : IsSign τ) (k : ℝ) (J : Jet) :
    2 * Bf (t W) (-τ * k) (z (-τ * R)) J =
      (1 - τ * R) * C τ W k R (normalizeJet τ W k R J) := by
  have hd := (d_pos hR).ne'
  have ht : t W * (1 - t W) = W * t W ^ 2 := by unfold t; field_simp; ring
  rw [Bf, ht, (angle_coefficients hW).2.2.2]
  simp only [C, G, v, z, normalizeJet]
  rcases hτ with rfl | rfl <;> field_simp <;> unfold d <;> ring

theorem residual_identities (hW : 0 < W) (hR : |R| < 1) (hτ : IsSign τ) (k p : ℝ) (J : Jet) :
    let Y := normalizeJet τ W k R J
    max (cone (x W * v k R Y) (C τ W k R Y) - x W * p) 0 =
      2 * E p (t W) (-τ * k) (z (-τ * R)) J / (1 - τ * R) ∧
    max Y.d₁ 0 = 2 * t W ^ 2 * M J / d R := by
  let Y := normalizeJet τ W k R J
  have hz : z (-τ * R) = (1 - τ * R) / 2 := by unfold z; ring
  have hg := sign_gap hτ hR
  have hp : 0 ≤ z (-τ * R) := by rw [hz]; positivity
  have hb : Bf (t W) (-τ * k) (z (-τ * R)) J = z (-τ * R) * C τ W k R Y := by
    have h := Bf_normalize hW hR hτ k J
    rw [hz] at h ⊢
    unfold Y; linarith
  have hv := (normalizeJet_transverse hR hτ W k J).1
  have hmax (b : ℝ) : max (z (-τ * R) * b) 0 = z (-τ * R) * max b 0 := by
    rw [mul_max_of_nonneg _ _ hp, mul_zero]
  constructor
  · rw [E, hb, (angle_coefficients hW).2.2.1, mul_comm (x W) (z _), mul_assoc,
      cone_scale hp, mul_assoc, ← mul_sub, hmax]
    rw [hv, hz]
    field_simp
    rcases hτ with rfl | rfl <;> simp [cone, Y]
  · have hd := d_pos hR
    rw [M, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 * t W ^ 2), mul_zero,
      ← max_div_div_right hd.le, zero_div]
    simp [normalizeJet, mul_neg]

end DelaunayDirect.WeakPrice.Repair
