import DelaunayChains.SignedPotential.SlideHeights
import DelaunayChains.SignedPotential.SlideLower

namespace DelaunayChains.SignedPotential

open ODEModel Interfaces Set Real

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) {x z : ℝ}

theorem ell_sq_Icc (hx : x ∈ Icc (0 : ℝ) 1) : ell x ^ 2 = 1 - x ^ 2 :=
  sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))

theorem one_sub_cube_eq_ell_sq_mul (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - x ^ 3 = ell x ^ 2 * ((1 + x + x ^ 2) / (1 + x)) := by
  have h : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx.1
  rw [ell_sq_Icc hx, ← mul_div_assoc, eq_div_iff h.ne']
  ring

theorem B_o_z_upper_eq (x z : ℝ) :
    B_o_z B true x z = -(1 + (1 - x ^ 3) * dualSlope B z) := by
  rw [neg_add, ← sub_eq_add_neg]
  rfl

theorem slideValue_upper_eq (x : ℝ) (hz : 0 ≤ z) :
    let t := ell x
    let e := 1 - x ^ 3
    let p := dualSlope B z
    let D := S.D_dual B.b_zero z
    slideValue B x z (B_o_z B true x z) =
      t * (1 + x * z) * √(S.C ^ 2 - (1 + e * p) ^ 2) - (1 - x ^ 2) +
        e * x * ((x + z) * p - D) - 3 * t ^ 2 * x ^ 2 * D := by
  rw [slideValue, B_o_of_nonneg B x hz, B_o_x_of_nonneg B x hz, B_o_z_upper_eq, neg_sq]
  unfold ell
  ring

def slideCubic (x z : ℝ) : ℝ :=
  let t := ell x
  let e := 1 - x ^ 3
  let p := dualSlope B z
  let D := S.D_dual B.b_zero z
  (1 + x * z) * √(S.C ^ 2 - (1 + e * p) ^ 2) - t +
    t * ((1 + x + x ^ 2) / (1 + x)) * x * ((x + z) * p - D) - 3 * t * x ^ 2 * D

theorem slideValue_upper_factor (hx : x ∈ Icc (0 : ℝ) 1) (hz : 0 ≤ z) :
    slideValue B x z (B_o_z B true x z) = ell x * slideCubic B x z := by
  rw [slideValue_upper_eq B x hz, slideCubic]
  dsimp only
  rw [← ell_sq_Icc hx, one_sub_cube_eq_ell_sq_mul hx]
  ring

theorem slideCubic_pos (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < S.C ^ 2 - B_o_z B true x z ^ 2 ∧ 0 < slideCubic B x z := by
  rw [B_o_z_upper_eq, neg_sq]
  exact B.cert_slide_pos_branch x hx z hz (dualSlope B z) (hasDerivWithinAt_D_dual_unit B hz)

theorem slideValue_upper_nonneg (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ slideValue B x z (B_o_z B true x z) := by
  rw [slideValue_upper_factor B hx hz.1]
  exact mul_nonneg (sqrt_nonneg _) (slideCubic_pos B hx hz).2.le

theorem slideValue_upper_eq_zero_iff (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    slideValue B x z (B_o_z B true x z) = 0 ↔ x = 1 := by
  rw [slideValue_upper_factor B hx hz.1, mul_eq_zero_iff_right (slideCubic_pos B hx hz).2.ne']
  rcases hx.2.eq_or_lt with rfl | h
  · simp [ell]
  exact iff_of_false (ell_pos ⟨hx.1, h⟩).ne' h.ne

theorem slideValue_nonneg (upper : Bool) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (z : ℝ) (hz : z ∈ heightPiece upper) : 0 ≤ slideValue B x z (B_o_z B upper x z) := by
  cases upper
  · exact slideValue_lower_nonneg B hx hz
  exact slideValue_upper_nonneg B hx hz

theorem one_sign (σ : Bool) (γ ψ θ₁ θ₂ : ℝ)
    (h₁ : SignedDomain σ γ ψ θ₁) (h₂ : SignedDomain σ γ ψ θ₂) (hθ : θ₁ ≤ θ₂) :
    H B σ γ ψ θ₁ ≤ H B σ γ ψ θ₂ :=
  one_sign_of_slide B (slideValue_nonneg B) σ γ ψ θ₁ θ₂ h₁ h₂ hθ

end

end DelaunayChains.SignedPotential
