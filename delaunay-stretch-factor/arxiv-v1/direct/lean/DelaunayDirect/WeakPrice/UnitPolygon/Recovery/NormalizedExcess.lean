module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.NormalizationDerivatives

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

variable {b : ℕ} {V τ w : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p : StripPoint}

theorem ℓ_stripT (hw : 0 < w) : ℓ (stripT w) = stripX w := by
  rw [ℓ, stripX, div_eq_div_iff (lam_pos _).ne' (by positivity)]
  unfold w₀ lam stripT
  field_simp
  ring

theorem c₀_stripT (hw : 0 < w) : c₀ (stripT w) = -stripC w := by
  rw [c₀, stripC, ← neg_div, div_eq_div_iff (lam_pos _).ne' (by positivity)]
  unfold lam stripT
  field_simp
  ring

theorem two_mul_B_f_signed_eq (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    2 * B_f (recoveredValue b Q) (signedStripCenter τ p) =
      1 - τ * fderiv ℝ (stripH b Q) p (0, 1, 0) -
        stripC p.1 * (stripH b Q p - p.2.1 * fderiv ℝ (stripH b Q) p (0, 1, 0)) -
        d_r (tanh p.2.2) * p.1 * fderiv ℝ (normalizedValue b Q) p (1, 0, 0) +
        (tanh p.2.2 - τ) * stripC p.1 *
          rowV p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p) := by
  rw [B_f, mul_add, mul_add, ← mul_assoc 2 (w₀ _), mul_left_comm 2 (c₀ _),
    mul_sub 2, mul_sub 2, mul_left_comm 2 (signedStripCenter τ p).2.1,
    show (signedStripCenter τ p).1 = stripT p.1 from rfl,
    c₀_stripT ((s_pos b).trans_le hp.1.1), two_mul_w₀_fderiv_signed_t hq hb hp hτ,
    two_mul_recoveredValue_signedStripCenter hq hb hp hτ, two_mul_fderiv_signed_k hq hb hp hτ,
    fderiv_signed_z hq hb hp hτ]
  simp only [signedStripCenter]
  rcases (abs_eq zero_le_one).mp hτ with rfl | rfl <;> ring

theorem two_mul_B_f_signedStripCenter (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    2 * B_f (recoveredValue b Q) (signedStripCenter τ p) =
      (1 - τ * tanh p.2.2) * rowC τ p.1 (stripC p.1) p.2.1 (tanh p.2.2)
        (valueSlopes (normalizedValue b Q) p) := by
  rw [two_mul_B_f_signed_eq hq hb hp hτ, one_sub_mul_fderiv_stripH_k hq hp hτ,
    stripH_eq, fderiv_stripH_k hq hp]
  simp only [rowC, valueSlopes, d_r]
  rcases (abs_eq zero_le_one).mp hτ with rfl | rfl <;> ring

private theorem scaled_excess_div {Z : ℝ} (hZ : 0 < Z) (hτ : |τ| = 1) (x v C V : ℝ) :
    max (𝒩 (x * Z * (-τ * v)) (Z * C) - x * Z * V) 0 / Z =
      max (𝒩 (x * v) C - x * V) 0 := by
  have hs : 𝒩 (-τ * (x * v)) C = 𝒩 (x * v) C := by
    rcases (abs_eq zero_le_one).mp hτ with rfl | rfl <;> simp
  rw [show x * Z * (-τ * v) = Z * (-τ * (x * v)) by ring, 𝒩_mul_of_nonneg hZ.le, hs,
    show x * Z * V = Z * (x * V) by ring, ← mul_sub, div_eq_iff hZ.ne',
    mul_comm _ Z, mul_max_of_nonneg _ _ hZ.le, mul_zero]

theorem normalizedExcess_eq (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    max (𝒩 (stripX p.1 * rowV p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p))
      (rowC τ p.1 (stripC p.1) p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p)) -
        stripX p.1 * V) 0 =
      E_f (recoveredValue b Q) V (signedStripCenter τ p) / (signedStripCenter τ p).2.2 := by
  have hZ := recoveryBox_z_pos (signedStripCenter_mapsTo b hτ hp)
  have hB : B_f (recoveredValue b Q) (signedStripCenter τ p) =
      (signedStripCenter τ p).2.2 * rowC τ p.1 (stripC p.1) p.2.1 (tanh p.2.2)
        (valueSlopes (normalizedValue b Q) p) := by
    rw [show (signedStripCenter τ p).2.2 = (1 - τ * tanh p.2.2) / 2 from rfl,
      div_mul_eq_mul_div, ← two_mul_B_f_signedStripCenter hq hb hp hτ,
      mul_div_cancel_left₀ _ two_ne_zero]
  rw [E_f, hB, fderiv_signed_z hq hb hp hτ, show (signedStripCenter τ p).1 = stripT p.1 from rfl,
    ℓ_stripT ((s_pos b).trans_le hp.1.1), scaled_excess_div hZ hτ]

theorem normalizedExcess_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    max (𝒩 (stripX p.1 * rowV p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p))
      (rowC τ p.1 (stripC p.1) p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p)) -
        stripX p.1 * V) 0 ≤ ε b ^ 9 :=
  (normalizedExcess_eq hq hb hp hτ).trans_le
    (E_f_recoveredValue_div_le_ε_pow_nine hq hb hV₀ hV (signedStripCenter_mapsTo b hτ hp))

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
