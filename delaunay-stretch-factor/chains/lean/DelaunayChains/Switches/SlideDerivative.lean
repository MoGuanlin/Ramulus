import DelaunayChains.Switches.SlideGap
import DelaunayChains.Switches.SwitchGeometry

namespace DelaunayChains.Switches

open ODEModel Interfaces Real Set Filter Topology

noncomputable section

variable {σ : Bool} {γ ψ θ : ℝ}

def signedNormal (σ : Bool) (ψ θ : ℝ) : ℝ := sgn σ * normal σ ψ θ

theorem cos_signedNormal_pos (h : SignedDomain σ γ ψ θ) :
    0 < cos (signedNormal σ ψ θ) := by
  cases σ <;> simpa [signedNormal, sgn] using (chord_factors_pos h).2

theorem signedNormal_deriv (σ : Bool) (ψ θ : ℝ) :
    HasDerivAt (signedNormal σ ψ) (-cos θ) θ := by
  refine ((((hasDerivAt_sin θ).const_mul (sgn σ)).const_sub ψ).const_mul
    (sgn σ)).congr_deriv ?_
  cases σ <;> simp [sgn]

theorem height_differentiableAt (h : SignedDomain σ γ ψ θ) :
    DifferentiableAt ℝ (height σ γ ψ) θ := by
  obtain ⟨ht, hc⟩ := chord_factors_pos h
  have hd := (mul_pos ht hc).ne'
  unfold height normal
  fun_prop (disch := exact hd)

theorem height_deriv (h : SignedDomain σ γ ψ θ) :
    sin θ * deriv (height σ γ ψ) θ =
      cos θ * (cos θ - height σ γ ψ θ) +
      sin θ * (1 - cos θ * height σ γ ψ θ) * tan (signedNormal σ ψ θ) := by
  have hp := signedNormal_deriv σ ψ θ
  have hc := cos_signedNormal_pos h
  have hd := (hasDerivAt_sin θ).fun_mul hp.cos
  have hn := ((hasDerivAt_cos θ).fun_mul hp.sin).const_sub (sgn σ * sin γ)
  have he : (fun a => height σ γ ψ a * (sin a * cos (signedNormal σ ψ a))) =ᶠ[𝓝 θ]
      (fun a => sgn σ * sin γ - cos a * sin (signedNormal σ ψ a)) := by
    filter_upwards [hd.continuousAt.eventually_ne (mul_pos (chord_factors_pos h).1 hc).ne']
      with a ha
    have hz : height σ γ ψ a = (sgn σ * sin γ - cos a * sin (signedNormal σ ψ a)) /
        (sin a * cos (signedNormal σ ψ a)) := by
      cases σ <;> simp [height, signedNormal, sgn]
      ring
    rw [hz, div_mul_cancel₀ _ ha]
  have hv := ((height_differentiableAt h).hasDerivAt.fun_mul hd).unique
    (hn.congr_of_eventuallyEq he)
  rw [tan_eq_sin_div_cos, ← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hc.ne']
  linear_combination hv

theorem crossingX_deriv (h : SignedDomain σ γ ψ θ) :
    HasDerivAt (crossingX σ γ ψ)
      (sin θ * (1 - cos θ * height σ γ ψ θ) / cos (signedNormal σ ψ θ)) θ := by
  have hp := signedNormal_deriv σ ψ θ
  have hz := (hasDerivAt_sin θ).fun_mul (height_differentiableAt h).hasDerivAt
  have he : crossingX σ γ ψ = fun a => (-cos a) * cos (signedNormal σ ψ a) +
      sin a * height σ γ ψ a * sin (signedNormal σ ψ a) := by
    funext a
    cases σ <;> simp [crossingX, signedNormal, sgn]
  rw [he]
  refine (((hasDerivAt_cos θ).neg.fun_mul hp.cos).fun_add (hz.fun_mul hp.sin)).congr_deriv ?_
  have hc := cos_signedNormal_pos h
  simp only [Pi.neg_apply, height_deriv h, tan_eq_sin_div_cos]
  field_simp
  linear_combination sin θ * (1 - cos θ * height σ γ ψ θ) * sin_sq_add_cos_sq (signedNormal σ ψ θ)

def slideX (side : Bool) (θ : ℝ) : ℝ := sgn side * (-cos θ)

def slideV (side σ : Bool) (γ ψ θ : ℝ) : ℝ := sgn side * height σ γ ψ θ

variable {side cubic : Bool} {S : ShootingBounds} (B : BoxBounds S)

theorem ell_slideX (side : Bool) (h : SignedDomain σ γ ψ θ) :
    ell (slideX side θ) = sin θ := by
  have hx : slideX side θ ^ 2 = cos θ ^ 2 := by cases side <;> simp [slideX, sgn]
  rw [ell, hx, ← sin_sq, Real.sqrt_sq (chord_factors_pos h).1.le]

def slidePiece (side cubic σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  L_pi2 - θ + S.C * crossingX σ γ ψ θ -
    sin θ * (sgn side * BoPiece B cubic (slideX side θ) (slideV side σ γ ψ θ))

theorem potential_eq_piece (hx : 0 ≤ slideX side θ) (hv : BoSide cubic (slideV side σ γ ψ θ)) :
    potential B σ γ ψ θ = slidePiece B side cubic σ γ ψ θ := by
  rw [potential_eq_crossing, slidePiece, ← Bo_eq_piece B hv]
  cases side <;> simp [slideX, sgn] at hx
  · simp [slideX, slideV, sgn, f_of_nonneg B hx]
  · simp [slideX, slideV, sgn, f, hx]

theorem slidePiece_deriv (h : SignedDomain σ γ ψ θ) (hv : BoSide cubic (slideV side σ γ ψ θ)) :
    HasDerivAt (slidePiece B side cubic σ γ ψ)
      (slideRate B cubic (slideX side θ) (slideV side σ γ ψ θ) (signedNormal σ ψ θ)) θ := by
  have hx : HasDerivAt (slideX side) (sgn side * sin θ) θ := by
    refine ((hasDerivAt_cos θ).neg.const_mul (sgn side)).congr_deriv ?_
    rw [neg_neg]
  have hz : HasDerivAt (slideV side σ γ ψ) (sgn side * deriv (height σ γ ψ) θ) θ :=
    (height_differentiableAt h).hasDerivAt.const_mul _
  have hf := (BoPiece_deriv B cubic hx hz).const_mul (sgn side)
  have hm := ((hasDerivAt_id' θ).const_sub L_pi2).fun_add ((crossingX_deriv h).const_mul S.C)
  refine (hm.fun_sub ((hasDerivAt_sin θ).fun_mul hf)).congr_deriv ?_
  dsimp only [slideRate]
  rw [ell_slideX side h, Bo_eq_piece B hv]
  have he := congrArg (fun d => -BoZ B cubic (slideX side θ) (slideV side σ γ ψ θ) * d)
    (height_deriv h)
  have hs : sgn side = 1 ∨ sgn side = -1 := by cases side <;> simp [sgn]
  rcases hs with hs | hs <;> simp only [slideX, slideV, hs] at he ⊢ <;> linear_combination he

theorem slidePiece_deriv_nonneg (h : SignedDomain σ γ ψ θ) (hx : 0 ≤ slideX side θ)
    (hv : BoSide cubic (slideV side σ γ ψ θ)) :
    ∃ d, 0 ≤ d ∧ HasDerivAt (slidePiece B side cubic σ γ ψ) d θ := by
  have hx' : slideX side θ ≤ 1 := by
    cases side <;> simp [slideX, sgn]
    · exact cos_le_one θ
    · exact neg_le.mpr (neg_one_le_cos θ)
  have hv' : slideV side σ γ ψ θ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, slideV, abs_mul, show |sgn side| = 1 by cases side <;> simp [sgn],
      one_mul]
    exact (abs_lt.mpr (height_mem h)).le
  exact ⟨_, slideRate_nonneg B ⟨hx, hx'⟩ hv' hv (cos_signedNormal_pos h), slidePiece_deriv B h hv⟩

end

end DelaunayChains.Switches
