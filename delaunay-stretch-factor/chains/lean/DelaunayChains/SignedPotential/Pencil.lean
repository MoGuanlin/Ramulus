import DelaunayChains.SignedPotential.SignedState

namespace DelaunayChains.SignedPotential

open ODEModel Interfaces Set Real

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) (σ : Bool) {φ η θ : ℝ}

def pencilGamma (φ η θ : ℝ) : ℝ := arcsin (η * sin θ + cos θ * sin φ)

theorem pencil_arg_abs_lt_one (hη : |η| < cos φ) (θ : ℝ) :
    |η * sin θ + cos θ * sin φ| < 1 := by
  have hη' := sq_lt_sq' (abs_lt.mp hη).1 (abs_lt.mp hη).2
  have h : η ^ 2 + sin φ ^ 2 < 1 := by linarith only [hη', sin_sq_add_cos_sq φ]
  rw [← sq_lt_one_iff_abs_lt_one]
  calc
    _ ≤ (η ^ 2 + sin φ ^ 2) * (sin θ ^ 2 + cos θ ^ 2) := by
      nlinarith only [sq_nonneg (η * cos θ - sin θ * sin φ)]
    _ < 1 := by rwa [sin_sq_add_cos_sq, mul_one]

theorem sin_pencilGamma (hη : |η| < cos φ) (θ : ℝ) :
    sin (pencilGamma φ η θ) = η * sin θ + cos θ * sin φ :=
  sin_arcsin' (abs_le.mp (pencil_arg_abs_lt_one hη θ).le)

theorem normalAngle_pencil (φ θ : ℝ) :
    normalAngle σ (φ + signVal σ * sin θ) θ = φ := add_sub_cancel_right _ _

theorem signedDomain_pencil (hφ : |φ| < L_pi2) (hη : |η| < cos φ) (hθ : θ ∈ Ioo 0 π) :
    SignedDomain σ (pencilGamma φ η θ) (φ + signVal σ * sin θ) θ := by
  have ha := abs_lt.mp (pencil_arg_abs_lt_one hη θ)
  have hγ : |pencilGamma φ η θ| < L_pi2 :=
    abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr ha.1, arcsin_lt_pi_div_two.mpr ha.2⟩
  have ht := sin_pos_of_mem_Ioo hθ
  rw [signedDomain_iff, normalAngle_pencil, chord_signs_iff hγ hφ hθ,
    sin_pencilGamma hη, add_sub_cancel_right, abs_mul, abs_of_pos ht, mul_comm]
  exact mul_lt_mul_of_pos_left hη ht

theorem crossingHeight_pencil (hη : |η| < cos φ) (hθ : θ ∈ Ioo 0 π) :
    crossingHeight σ (pencilGamma φ η θ) (φ + signVal σ * sin θ) θ =
      signVal σ * η / cos φ := by
  have ht := (sin_pos_of_mem_Ioo hθ).ne'
  unfold crossingHeight
  dsimp only
  rw [normalAngle_pencil, sin_pencilGamma hη, add_sub_cancel_right]
  rw [← mul_assoc, mul_comm (sin θ), mul_div_mul_right _ _ ht]

def pencilExpr (φ η θ : ℝ) : ℝ :=
  let γ := pencilGamma φ η θ
  let ψ := φ + signVal σ * sin θ
  (L_pi2 - θ - H B σ γ ψ θ) / sin θ +
    S.C * (η * tan φ - (cos θ / sin θ) * cos φ)

theorem pencilExpr_eq (hφ : |φ| < L_pi2) (hη : |η| < cos φ) (hθ : θ ∈ Ioo 0 π) :
    pencilExpr B σ φ η θ = f B (cos θ) (signVal σ * η / cos φ) := by
  have hx := crossingOffset_eq (signedDomain_pencil σ hφ hη hθ)
  rw [normalAngle_pencil, sin_pencilGamma hη, add_sub_cancel_right] at hx
  have ht := (sin_pos_of_mem_Ioo hθ).ne'
  unfold pencilExpr
  dsimp only
  rw [H, hx, crossingHeight_pencil σ hη hθ]
  field_simp
  ring

theorem pencil (φ η θ₁ θ₂ : ℝ) (hφ : |φ| < L_pi2) (hη : |η| < cos φ)
    (h₁ : 0 < θ₁) (h₁₂ : θ₁ ≤ θ₂) (h₂ : θ₂ < π) :
    pencilExpr B σ φ η θ₁ ≤ pencilExpr B σ φ η θ₂ := by
  have ha : θ₁ ∈ Ioo 0 π := ⟨h₁, h₁₂.trans_lt h₂⟩
  have hb : θ₂ ∈ Ioo 0 π := ⟨h₁.trans_le h₁₂, h₂⟩
  have hz := crossingHeight_abs_lt_one (signedDomain_pencil σ hφ hη ha)
  rw [crossingHeight_pencil σ hη ha] at hz
  rw [pencilExpr_eq B σ hφ hη ha, pencilExpr_eq B σ hφ hη hb]
  exact antitone_f B (abs_le.mp hz.le) (cos_le_cos_of_nonneg_of_le_pi h₁.le h₂.le h₁₂)

end

end DelaunayChains.SignedPotential
