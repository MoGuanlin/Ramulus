import DelaunayDirect.WordTransfer.CapMonotonicity

namespace DelaunayDirect.WordTransfer

open DirectModel Real Set

noncomputable section

namespace Cap

variable {H F : ℝ → ℝ → ℝ → ℝ → ℝ} {ι : Type*} {φ z a θ : ℝ}

def residual (H : ℝ → ℝ → ℝ → ℝ → ℝ) (s : Args) (D : Args →L[ℝ] ℝ) : ℝ :=
  let (γ, φ, θ, ψ) := s
  cos θ * (P_pi2 - θ - eval H s + (ψ - φ) * D (0, 0, 0, 1)) +
    sin θ * (1 + D (0, 0, 1, 0)) - U0_cap * cos φ -
    (sin φ - sin γ * cos θ) / cos γ * D (1, 0, 0, 0)

def Pieces.H4 (P : Pieces H ι) : Prop :=
  ∀ j, ∀ s ∈ sigma, s ∈ P.Z j → residual H s (fderiv ℝ (eval (P.formula j)) s) ≤ 0

private theorem direction (D : Args →L[ℝ] ℝ) (g k : ℝ) :
    D (g, 0, 1, k) = g * D (1, 0, 0, 0) + D (0, 0, 1, 0) + k * D (0, 0, 0, 1) := by
  have h : ((g, 0, 1, k) : Args) =
      g • ((1, 0, 0, 0) : Args) + (0, 0, 1, 0) + k • ((0, 0, 0, 1) : Args) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  rw [h, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem TrialParams.expr_deriv (p : TrialParams φ z a) (ht : θ ∈ Ioo 0 π)
    {D : Args →L[ℝ] ℝ} (hD : HasFDerivAt (eval F) D (curve φ z a θ))
    (he : eval F (curve φ z a θ) = eval H (curve φ z a θ)) :
    HasDerivAt (expr F φ z a) (-residual H (curve φ z a θ) D / sin θ ^ 2) θ := by
  obtain ⟨g, k, hc, hg, hk⟩ := p.curve_deriv ht
  have hF := hD.comp_hasDerivAt θ hc
  have hnum := (((hasDerivAt_id' θ).const_sub P_pi2).fun_sub hF).fun_sub
    (((hasDerivAt_cos θ).const_mul U0_cap).mul_const (cos φ))
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  apply (hnum.fun_div (hasDerivAt_sin θ) hs.ne').congr_deriv
  apply congrArg (· / sin θ ^ 2)
  rw [Function.comp_apply, he, direction]
  have hg' := congrArg Neg.neg hg
  rw [← neg_div, neg_sub] at hg'
  simp only [residual, curve, ← hg']
  linear_combination U0_cap * cos φ * sin_sq_add_cos_sq θ - D (0, 0, 0, 1) * hk

theorem Pieces.trialMono_of_H4 [Finite ι] (P : Pieces H ι) (h4 : P.H4) : TrialMono H := by
  apply P.trialMono_of_incident
  intro φ z a θ p ht j hj
  have hs := p.curve_mem_sigma ht
  have hd := ((P.smooth j _ hs.1 hj).differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨_, p.expr_deriv ht hd (P.agree j _ hs.1 hj),
    div_nonneg (neg_nonneg.mpr (h4 j _ hs hj)) (sq_nonneg _)⟩

end Cap

theorem cap_U0_of_H4 {H : ℝ → ℝ → ℝ → ℝ → ℝ} {ι : Type*} [Finite ι]
    (hf : Cap.FaceBounds H) (P : Cap.Pieces H ι) (h4 : P.H4) (W : PhysWord) :
    W.PassesAt U0_cap :=
  cap_U0_of_trial_mono hf (P.trialMono_of_H4 h4) W

end

end DelaunayDirect.WordTransfer
