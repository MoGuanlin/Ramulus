import DelaunayChains.Switches.SwitchGeometry

namespace DelaunayChains.Switches

open ODEModel Interfaces Real Set

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S)

theorem Bo_monotone {z : ℝ} (hz : z ≤ 1) :
    MonotoneOn (fun x => Bo B x z) (Ici 0) := by
  intro x hx y _ hxy
  dsimp only
  rcases le_total z 0 with h | h
  · simp only [Bo, ite_eq_left h, le_refl]
  rw [Bo_of_nonneg B x h, Bo_of_nonneg B y h]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ hx hxy 3) _) (D_nonneg B ⟨h, hz⟩)) _

theorem f_antitone {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Antitone (fun c => f B c z) := by
  have left {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) : f B y z ≤ f B x z := by
    have hx := hxy.trans hy
    rw [f, ite_eq_left hy, f, ite_eq_left hx]
    exact Bo_monotone B hz.2 (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_le_neg hxy)
  have right {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) : f B y z ≤ f B x z := by
    have hy := hx.trans hxy
    rw [f_of_nonneg B hy, f_of_nonneg B hx]
    exact neg_le_neg (Bo_monotone B (neg_le.mpr hz.1) hx hy hxy)
  intro x y hxy
  rcases le_total y 0 with hy | hy
  · exact left hxy hy
  rcases le_total 0 x with hx | hx
  · exact right hxy hx
  exact (right hy le_rfl).trans (left hx le_rfl)

def pencilAngle (φ η θ : ℝ) : ℝ := arcsin (η * sin θ + cos θ * sin φ)

variable {φ η θ : ℝ}

theorem pencil_arg_mem (hη : |η| < cos φ) (θ : ℝ) :
    η * sin θ + cos θ * sin φ ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hη
  have h : η ^ 2 + sin φ ^ 2 < 1 := by
    linarith only [sq_lt_sq' hl hu, sin_sq_add_cos_sq φ]
  rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one]
  calc
    _ ≤ (η * sin θ + cos θ * sin φ) ^ 2 + (η * cos θ - sin θ * sin φ) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = η ^ 2 + sin φ ^ 2 := by
      linear_combination (η ^ 2 + sin φ ^ 2) * sin_sq_add_cos_sq θ
    _ < 1 := h

theorem sin_pencilAngle (hη : |η| < cos φ) (θ : ℝ) :
    sin (pencilAngle φ η θ) = η * sin θ + cos θ * sin φ :=
  sin_arcsin' (Ioo_subset_Icc_self (pencil_arg_mem hη θ))

theorem pencil_domain (σ : Bool) (hφ : |φ| < L_pi2) (hη : |η| < cos φ)
    (hθ : θ ∈ Ioo 0 π) :
    SignedDomain σ (pencilAngle φ η θ) (φ + sgn σ * sin θ) θ := by
  let γ := pencilAngle φ η θ
  have hγ : γ ∈ Icc (-(π / 2)) (π / 2) := arcsin_mem_Icc _
  have ht := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hl : sin (φ - θ) < sin γ := by
    unfold γ
    rw [sin_sub, sin_pencilAngle hη]
    linarith only [mul_lt_mul_of_pos_right (abs_lt.mp hη).1 ht]
  have hu : sin γ < sin (φ + θ) := by
    unfold γ
    rw [sin_add, sin_pencilAngle hη]
    linarith only [mul_lt_mul_of_pos_right (abs_lt.mp hη).2 ht]
  have cmp {x y : ℝ} (hx : x ≤ π / 2) (hy : -(π / 2) ≤ y) (h : sin x < sin y) : x < y :=
    lt_of_not_ge (fun he => h.not_ge (sin_le_sin_of_le_of_le_pi_div_two hy hx he))
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hφ
  unfold L_pi2 at h₁ h₂
  have h₃ := cmp (by linarith [hθ.1]) hγ.1 hl
  have h₄ := cmp hγ.2 (by linarith [hθ.1]) hu
  have h₅ : -(φ - θ) - π < γ := cmp (by linarith [hθ.2]) hγ.1
    (by rw [sin_sub_pi, sin_neg, neg_neg]; exact hl)
  have h₆ : γ < π - (φ + θ) := cmp hγ.2 (by linarith [hθ.2])
    (by rwa [sin_pi_sub])
  change |γ - normal σ (φ + sgn σ * sin θ) θ| < θ ∧
    θ < π - |γ + normal σ (φ + sgn σ * sin θ) θ|
  rw [normal, add_sub_cancel_right, lt_sub_comm, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem pencil_height (σ : Bool) (hη : |η| < cos φ) (hθ : θ ∈ Ioo 0 π) :
    height σ (pencilAngle φ η θ) (φ + sgn σ * sin θ) θ = sgn σ * η / cos φ := by
  have ht := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [height, normal, add_sub_cancel_right, sin_pencilAngle hη, add_sub_cancel_right]
  field_simp

theorem normalized_potential {σ : Bool} {γ ψ : ℝ} (h : SignedDomain σ γ ψ θ) :
    (L_pi2 - θ - potential B σ γ ψ θ) / sin θ + S.C * (crossingX σ γ ψ θ / sin θ) =
      f B (cos θ) (height σ γ ψ θ) := by
  have ht := (chord_factors_pos h).1
  rw [potential_eq_crossing]
  field_simp
  ring

def pencilExpr (σ : Bool) (φ η θ : ℝ) : ℝ :=
  (L_pi2 - θ - potential B σ (pencilAngle φ η θ) (φ + sgn σ * sin θ) θ) / sin θ +
    S.C * (η * tan φ - cos θ / sin θ * cos φ)

theorem pencil_eq (σ : Bool) (hφ : |φ| < L_pi2) (hη : |η| < cos φ)
    (hθ : θ ∈ Ioo 0 π) :
    pencilExpr B σ φ η θ = f B (cos θ) (sgn σ * η / cos φ) := by
  have h := pencil_domain σ hφ hη hθ
  have ht := (chord_factors_pos h).1
  have hc := (abs_nonneg η).trans_lt hη
  have hx : crossingX σ (pencilAngle φ η θ) (φ + sgn σ * sin θ) θ / sin θ =
      η * tan φ - cos θ / sin θ * cos φ := by
    simp only [crossingX, normal, add_sub_cancel_right, pencil_height σ hη hθ, tan_eq_sin_div_cos]
    cases σ <;> simp [sgn] <;> field_simp <;> ring
  rw [pencilExpr, ← hx, normalized_potential B h, pencil_height σ hη hθ]

theorem pencil (σ : Bool) (φ η θ₁ θ₂ : ℝ) (hφ : |φ| < L_pi2) (hη : |η| < cos φ)
    (h₁ : 0 < θ₁) (h₁₂ : θ₁ ≤ θ₂) (h₂ : θ₂ < π) :
    pencilExpr B σ φ η θ₁ ≤ pencilExpr B σ φ η θ₂ := by
  have hi : θ₁ ∈ Ioo 0 π := ⟨h₁, h₁₂.trans_lt h₂⟩
  have ho : θ₂ ∈ Ioo 0 π := ⟨h₁.trans_le h₁₂, h₂⟩
  have hz := height_mem (pencil_domain σ hφ hη hi)
  rw [pencil_height σ hη hi] at hz
  rw [pencil_eq B σ hφ hη hi, pencil_eq B σ hφ hη ho]
  exact f_antitone B (Ioo_subset_Icc_self hz) (cos_le_cos_of_nonneg_of_le_pi h₁.le h₂.le h₁₂)

end

end DelaunayChains.Switches
