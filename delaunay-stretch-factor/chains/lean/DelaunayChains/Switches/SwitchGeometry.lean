import DelaunayChains.Switches.SwitchProjection

namespace DelaunayChains.Switches

open ODEModel Interfaces Real Set

noncomputable section

variable {σ : Bool} {γ ψ θ J : ℝ}

private theorem chord_bounds (h : SignedDomain σ γ ψ θ) :
    (-θ < γ - normal σ ψ θ ∧ γ - normal σ ψ θ < θ) ∧
    (-(π - θ) < γ + normal σ ψ θ ∧ γ + normal σ ψ θ < π - θ) := by
  change |γ - normal σ ψ θ| < θ ∧ θ < π - |γ + normal σ ψ θ| at h
  exact ⟨abs_lt.mp h.1, abs_lt.mp (by linarith [h.2])⟩

theorem signed_angles (h : SignedDomain σ γ ψ θ) :
    θ ∈ Ioo 0 π ∧ γ ∈ Ioo (-L_pi2) L_pi2 ∧ normal σ ψ θ ∈ Ioo (-L_pi2) L_pi2 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := chord_bounds h
  unfold L_pi2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem chord_factors_pos (h : SignedDomain σ γ ψ θ) :
    0 < sin θ ∧ 0 < cos (normal σ ψ θ) := by
  obtain ⟨hθ, _, hφ⟩ := signed_angles h
  exact ⟨sin_pos_of_pos_of_lt_pi hθ.1 hθ.2, cos_pos_of_mem_Ioo hφ⟩

theorem chord_endpoint_signs (h : SignedDomain σ γ ψ θ) :
    sin (normal σ ψ θ - θ) < sin γ ∧ sin γ < sin (normal σ ψ θ + θ) := by
  have compare {x y : ℝ} (h₁ : 0 < x - y) (h₂ : x - y < 2 * π)
      (h₃ : -π < x + y) (h₄ : x + y < π) : sin y < sin x := by
    rw [← sub_pos, sin_sub_sin]
    exact mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := chord_bounds h
  constructor <;> apply compare <;> linarith

theorem height_mem (h : SignedDomain σ γ ψ θ) : height σ γ ψ θ ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨ht, hc⟩ := chord_factors_pos h
  obtain ⟨hu, hl⟩ := chord_endpoint_signs h
  rw [sin_sub] at hu
  rw [sin_add] at hl
  have hs : |sgn σ| = 1 := by cases σ <;> simp [sgn]
  rw [mem_Ioo, ← abs_lt, height, abs_div, abs_of_pos (mul_pos ht hc), abs_mul, hs, one_mul,
    div_lt_one (mul_pos ht hc), abs_lt]
  constructor <;> linarith

def upperEndpoint (σ : Bool) (γ ψ θ : ℝ) : ℝ × ℝ :=
  let α := normal σ ψ θ - θ
  (-cos α, sin γ - sin α)

def crossingX (σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  let φ := normal σ ψ θ
  (-cos θ) * cos φ + sin θ * (sgn σ * height σ γ ψ θ) * sin φ

def upperDist (σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  sin θ * (1 + sgn σ * height σ γ ψ θ)

theorem upperDist_pos (h : SignedDomain σ γ ψ θ) : 0 < upperDist σ γ ψ θ := by
  apply mul_pos (chord_factors_pos h).1
  obtain ⟨hl, hu⟩ := height_mem h
  cases σ <;> simp [sgn] <;> linarith

theorem crossing_from_upper (h : SignedDomain σ γ ψ θ) :
    crossingX σ γ ψ θ = (upperEndpoint σ γ ψ θ).1 + upperDist σ γ ψ θ * sin (normal σ ψ θ) ∧
    upperDist σ γ ψ θ * cos (normal σ ψ θ) = (upperEndpoint σ γ ψ θ).2 := by
  constructor
  · simp only [crossingX, upperEndpoint, upperDist, cos_sub]
    ring
  obtain ⟨ht, hc⟩ := chord_factors_pos h
  have he : sgn σ * height σ γ ψ θ * (sin θ * cos (normal σ ψ θ)) =
      sin γ - cos θ * sin (normal σ ψ θ) := by
    rw [mul_assoc, height, div_mul_cancel₀ _ (mul_pos ht hc).ne']
    cases σ <;> simp [sgn]
  simp only [upperDist, upperEndpoint, sin_sub]
  linear_combination he

theorem switch_normal_turn (ψ : ℝ) (hJ : IsSwitchForward θ J) :
    normal false ψ J - normal true ψ θ = J - θ := by
  simp [normal, sgn]
  linarith [hJ.2.2]

theorem switch_endpoints (γ ψ : ℝ) (hJ : IsSwitchForward θ J) :
    upperEndpoint false γ ψ J = upperEndpoint true γ ψ θ ∧
    θ - γ + normal true ψ θ < J - γ + normal false ψ J := by
  have ht := switch_normal_turn ψ hJ
  have he : normal false ψ J - J = normal true ψ θ - θ := by linarith
  exact ⟨by simp only [upperEndpoint, he], by linarith [hJ.1]⟩

theorem switch_crossing_components (hJ : IsSwitchForward θ J)
    (hi : SignedDomain true γ ψ θ) (ho : SignedDomain false γ ψ J) :
    crossingX false γ ψ J - crossingX true γ ψ θ =
      upperDist false γ ψ J * sin (normal false ψ J) -
      upperDist true γ ψ θ * sin (normal true ψ θ) ∧
    upperDist true γ ψ θ * cos (normal true ψ θ) =
      upperDist false γ ψ J * cos (normal false ψ J) := by
  obtain ⟨hxi, hyi⟩ := crossing_from_upper hi
  obtain ⟨hxo, hyo⟩ := crossing_from_upper ho
  rw [(switch_endpoints γ ψ hJ).1] at hxo hyo
  rw [hxi, hxo, hyi, hyo, add_sub_add_left_eq_sub]
  exact ⟨rfl, rfl⟩

theorem switch_crossing_lt (hJ : IsSwitchForward θ J)
    (hi : SignedDomain true γ ψ θ) (ho : SignedDomain false γ ψ J) :
    crossingX true γ ψ θ < crossingX false γ ψ J := by
  obtain ⟨hx, hy⟩ := switch_crossing_components hJ hi ho
  have hs : 0 < sin (normal false ψ J - normal true ψ θ) := by
    rw [switch_normal_turn ψ hJ]
    exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr hJ.1)
      ((sub_lt_self J (signed_angles hi).1.1).trans hJ.2.1)
  rw [← sub_pos, hx]
  apply pos_of_mul_pos_left _ (chord_factors_pos hi).2.le
  refine (mul_pos (upperDist_pos ho) hs).trans_eq ?_
  rw [sin_sub]
  linear_combination sin (normal true ψ θ) * hy

private theorem advance_of_horizontal {a b φ χ x : ℝ} (hx : x = b * sin χ - a * sin φ)
    (hy : a * cos φ = b * cos χ) (hpos : 0 < x) :
    advance a b (χ - φ) = x := by
  have he : (b * sin χ - a * sin φ) ^ 2 + (a * cos φ - b * cos χ) ^ 2 =
      a ^ 2 + b ^ 2 - 2 * a * b * cos (χ - φ) := by
    rw [cos_sub]
    linear_combination a ^ 2 * sin_sq_add_cos_sq φ + b ^ 2 * sin_sq_add_cos_sq χ
  rw [advance, ← he, ← hx, hy, sub_self, zero_pow (by decide), add_zero, Real.sqrt_sq hpos.le]

private theorem advance_scale {t : ℝ} (ht : 0 < t) (a b d : ℝ) :
    advance (t * a) (t * b) d = t * advance a b d := by
  unfold advance
  rw [show (t * a) ^ 2 + (t * b) ^ 2 - 2 * (t * a) * (t * b) * cos d =
      t ^ 2 * (a ^ 2 + b ^ 2 - 2 * a * b * cos d) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

theorem switch_advance (hJ : IsSwitchForward θ J)
    (hi : SignedDomain true γ ψ θ) (ho : SignedDomain false γ ψ J) :
    crossingX false γ ψ J - crossingX true γ ψ θ =
      sin θ * advance (1 + height true γ ψ θ)
        (sin J / sin θ * (1 - height false γ ψ J)) (J - θ) := by
  obtain ⟨hx, hy⟩ := switch_crossing_components hJ hi ho
  have ht := (chord_factors_pos hi).1
  have h := advance_of_horizontal hx hy (sub_pos.mpr (switch_crossing_lt hJ hi ho))
  rw [← h, switch_normal_turn ψ hJ, ← advance_scale ht, ← mul_assoc, mul_div_cancel₀ _ ht.ne']
  simp [upperDist, sgn, sub_eq_add_neg]

variable {S : ShootingBounds} (B : BoxBounds S)

theorem potential_eq_crossing (σ : Bool) (γ ψ θ : ℝ) :
    potential B σ γ ψ θ = L_pi2 - θ + S.C * crossingX σ γ ψ θ -
      sin θ * f B (cos θ) (height σ γ ψ θ) := by
  cases σ <;> simp [potential, crossingX, sgn] <;> ring

theorem potential_switch_sub (hJ : IsSwitchForward θ J)
    (hi : SignedDomain true γ ψ θ) (ho : SignedDomain false γ ψ J) :
    potential B false γ ψ J - potential B true γ ψ θ =
      sin (π - θ) * switchGap B (π - θ) (π - J) (height true γ ψ θ) (height false γ ψ J) := by
  rw [potential_eq_crossing, potential_eq_crossing]
  dsimp only [switchGap]
  rw [sin_pi_sub, sin_pi_sub, cos_pi_sub, cos_pi_sub, neg_neg, neg_neg,
    show π - θ - (π - J) = J - θ by ring]
  have hr := mul_div_cancel₀ (sin J) (chord_factors_pos hi).1.ne'
  linear_combination S.C * switch_advance hJ hi ho - hJ.2.2 +
    (f B (cos J) (height false γ ψ J) + 1) * hr

theorem change_sign_of_reduced
    (hred : ∀ q ∈ Ioc 0 (L_pi2 + S.H), ∀ z ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      0 ≤ switchGap B q (S.wfun q) z v)
    (σ : Bool) (γ ψ θ J : ℝ) (hθ : 0 < θ) (hπ : θ < π) (hJ : IsSwitchForward θ J)
    (hi : SignedDomain σ γ ψ θ) (ho : SignedDomain (!σ) γ ψ J) :
    potential B σ γ ψ θ ≤ potential B (!σ) γ ψ J := by
  refine switch_of_positive_sign B ?_ σ hi ho
  intro g p hin hout
  rw [← sub_nonneg, potential_switch_sub B hJ hin hout, sin_pi_sub]
  exact mul_nonneg (sin_pos_of_pos_of_lt_pi hθ hπ).le
    (switchGap_of_reduced B hred (sub_lt_self π hθ) (switch_of_forward hJ)
      (Ioo_subset_Icc_self (height_mem hin)) (Ioo_subset_Icc_self (height_mem hout)))

end

end DelaunayChains.Switches
