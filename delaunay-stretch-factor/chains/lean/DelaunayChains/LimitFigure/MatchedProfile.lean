import DelaunayChains.LimitFigure.RunKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

variable {C x : ℝ} {J : Set ℝ} {t : ℝ → ℝ}

private theorem hasDerivWithinAt_affine_coeff
    (hx : x ∈ J) (ht : HasDerivWithinAt t (odeRHS C x (t x)) J x)
    {G : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {d : ℝ}
    (hG : HasDerivAt (G x) d (t x))
    (ha : DifferentiableAt ℝ a (t x)) (hb : DifferentiableAt ℝ b (t x))
    (he : ∀ y s, G y s = G x s + (A_coef C y - A_coef C x) * a s +
      (B_coef C y - B_coef C x) * b s) :
    HasDerivWithinAt (fun y => G y (t y))
      (d * odeRHS C x (t x) - B_coef C x * a (t x) + A_coef C x * b (t x)) J x := by
  have hA : HasDerivAt (A_coef C) (-B_coef C x) x := by
    rw [B_coef, ← mul_neg]
    exact (Real.hasDerivAt_cos x).const_mul C
  have hB : HasDerivAt (B_coef C) (A_coef C x) x := (Real.hasDerivAt_sin x).const_mul C
  have h₁ := (hA.sub_const (A_coef C x)).hasDerivWithinAt.mul
    (ha.hasDerivAt.comp_hasDerivWithinAt x ht)
  have h₂ := (hB.sub_const (B_coef C x)).hasDerivWithinAt.mul
    (hb.hasDerivAt.comp_hasDerivWithinAt x ht)
  have hd := ((hG.comp_hasDerivWithinAt x ht).add h₁).add h₂
  refine (hd.congr_deriv ?_).congr_of_mem (fun y _ => he y (t y)) hx
  simp [sub_eq_add_neg]

private theorem k_ss_mul_odeRHS {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hQ : Q_poly C x s < 0) :
    k_ss x s C * odeRHS C x s = (1 - B_coef C x - A_coef C x * s) / ell s ^ 3 := by
  rw [k_ss, odeRHS, ← ell_sq hs]
  field_simp [hQ.ne, (ell_pos hs).ne']

theorem hasDerivWithinAt_Z (ht : IsRegularProfile C J t) (hx : x ∈ J) :
    HasDerivWithinAt (Z_of C t (fun _ => 0)) (-k_s x (t x) C) J x := by
  obtain ⟨ht₀, ht₁, hQ, ht'⟩ := ht x hx
  have hs : t x ∈ Ioo (0 : ℝ) 1 := ⟨ht₀, ht₁⟩
  have he := (hasDerivAt_ell hs).differentiableAt
  have hn := (ell_pos hs).ne'
  unfold Z_of V_of
  simp only [add_zero]
  refine (hasDerivWithinAt_affine_coeff hx ht'
    (G := fun y s => V0_fun C y s - 1 - B_coef C y)
    (a := fun s => s ^ 3 / ell s ^ 3) (b := fun s => 1 / ell s - 1)
    (hasDerivAt_Z_control hs x C)
    ((differentiableAt_id.pow 3).div (he.pow 3) (pow_ne_zero 3 hn))
    (((differentiableAt_const (1 : ℝ)).div he hn).sub_const 1) ?_).congr_deriv ?_
  · intro y s
    unfold V0_fun
    ring
  · rw [mul_assoc, k_ss_mul_odeRHS hs hQ]
    unfold k_s
    field_simp
    linear_combination (A_coef C x - B_coef C x * t x) * ell_sq hs

theorem hasDerivWithinAt_neg_k_s (ht : IsRegularProfile C J t) (hx : x ∈ J) :
    HasDerivWithinAt (fun y => -k_s y (t y) C)
      (A_coef C x * t x / ell (t x) - B_coef C x * (1 / ell (t x) ^ 3 - 1) -
        (1 - B_coef C x - A_coef C x * t x) / ell (t x) ^ 3) J x := by
  obtain ⟨ht₀, ht₁, hQ, ht'⟩ := ht x hx
  have hs : t x ∈ Ioo (0 : ℝ) 1 := ⟨ht₀, ht₁⟩
  have he := (hasDerivAt_ell hs).differentiableAt
  have hn := (ell_pos hs).ne'
  refine (hasDerivWithinAt_affine_coeff hx ht'
    (G := fun y s => -k_s y s C)
    (a := fun s => 1 / ell s ^ 3 - 1) (b := fun s => s / ell s)
    (hasDerivAt_k_s hs x C).neg
    (((differentiableAt_const (1 : ℝ)).div (he.pow 3) (pow_ne_zero 3 hn)).sub_const 1)
    (differentiableAt_id.div he hn) ?_).congr_deriv ?_
  · intro y s
    unfold k_s
    ring
  · rw [neg_mul, k_ss_mul_odeRHS hs hQ]
    ring

end

end DelaunayChains.LimitFigure
