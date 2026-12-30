import DelaunayChains.SignedPotential.SignedState

namespace DelaunayChains.SignedPotential

open Interfaces Set Real

noncomputable section

variable {σ : Bool} {γ ψ θ : ℝ}

def arcPosition (side σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  θ + signVal side * (γ - normalAngle σ ψ θ)

theorem signedDomain_iff_arcPosition :
    SignedDomain σ γ ψ θ ↔ ∀ side, arcPosition side σ γ ψ θ ∈ Ioo 0 (π + signVal side * 2 * γ) := by
  rw [signedDomain_iff, lt_sub_comm, abs_lt, abs_lt, Bool.forall_bool]
  simp only [arcPosition, signVal, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, mem_Ioo]
  constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> constructor <;> constructor <;> linarith

theorem hasDerivAt_normalAngle (σ : Bool) (ψ θ : ℝ) :
    HasDerivAt (normalAngle σ ψ) (-(signVal σ * cos θ)) θ :=
  ((hasDerivAt_sin θ).const_mul (signVal σ)).const_sub ψ

theorem hasDerivAt_arcPosition (side σ : Bool) (γ ψ θ : ℝ) :
    HasDerivAt (arcPosition side σ γ ψ) (1 + signVal side * (signVal σ * cos θ)) θ := by
  exact ((hasDerivAt_id' θ).fun_add (((hasDerivAt_normalAngle σ ψ θ).const_sub γ).const_mul
    (signVal side))).congr_deriv (by rw [neg_neg])

theorem strictMonoOn_arcPosition (side σ : Bool) (γ ψ : ℝ) :
    StrictMonoOn (arcPosition side σ γ ψ) (Icc 0 π) := by
  have hd := hasDerivAt_arcPosition side σ γ ψ
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun θ _ => (hd θ).continuousAt.continuousWithinAt) (fun θ _ => (hd θ).hasDerivWithinAt) ?_
  intro θ hθ
  rw [interior_Icc] at hθ
  have h : |signVal side * (signVal σ * cos θ)| < 1 := by
    rw [abs_mul, abs_mul, abs_signVal, abs_signVal, one_mul, one_mul, ← sq_lt_one_iff_abs_lt_one]
    linarith only [sq_pos_of_pos (sin_pos_of_mem_Ioo hθ), sin_sq_add_cos_sq θ]
  linarith only [(abs_lt.mp h).1]

theorem ordConnected_signedDomain (σ : Bool) (γ ψ : ℝ) :
    OrdConnected {θ | SignedDomain σ γ ψ θ} := by
  constructor
  intro u hu v hv θ hθ
  have hu' := Ioo_subset_Icc_self (signedDomain_angles hu).2.2
  have hv' := Ioo_subset_Icc_self (signedDomain_angles hv).2.2
  have hθ' := Icc_subset_Icc hu'.1 hv'.2 hθ
  refine signedDomain_iff_arcPosition.mpr fun side => ?_
  have h := (strictMonoOn_arcPosition side σ γ ψ).monotoneOn
  exact ⟨(signedDomain_iff_arcPosition.mp hu side).1.trans_le (h hu' hθ' hθ.1),
    (h hθ' hv' hθ.2).trans_lt (signedDomain_iff_arcPosition.mp hv side).2⟩

theorem hasDerivAt_signedAngle (σ : Bool) (ψ θ : ℝ) :
    HasDerivAt (signedAngle σ ψ) (-cos θ) θ := by
  apply ((hasDerivAt_normalAngle σ ψ θ).const_mul (signVal σ)).congr_deriv
  cases σ <;> simp [signVal]

theorem cos_signedAngle_pos (h : SignedDomain σ γ ψ θ) : 0 < cos (signedAngle σ ψ θ) := by
  apply cos_pos_of_mem_Ioo
  rw [mem_Ioo, ← abs_lt, signedAngle, abs_mul, abs_signVal, one_mul]
  exact (signedDomain_angles h).2.1

theorem crossingHeight_eq_signed (σ : Bool) (γ ψ θ : ℝ) :
    crossingHeight σ γ ψ θ = (signVal σ * sin γ - cos θ * sin (signedAngle σ ψ θ)) /
      (sin θ * cos (signedAngle σ ψ θ)) := by
  cases σ <;> simp [crossingHeight, signedAngle, signVal]
  ring

def heightRate (t c z p : ℝ) : ℝ :=
  (c * (c - z) + t * (1 - c * z) * tan p) / t

theorem hasDerivAt_crossingHeight (h : SignedDomain σ γ ψ θ) :
    HasDerivAt (crossingHeight σ γ ψ)
      (heightRate (sin θ) (cos θ) (crossingHeight σ γ ψ θ) (signedAngle σ ψ θ)) θ := by
  have hp := hasDerivAt_signedAngle σ ψ θ
  have ht := (sin_pos_of_mem_Ioo (signedDomain_angles h).2.2).ne'
  have hc := (cos_signedAngle_pos h).ne'
  have hn := ((hasDerivAt_cos θ).fun_mul hp.sin).const_sub (signVal σ * sin γ)
  have hd := (hasDerivAt_sin θ).fun_mul hp.cos
  rw [show crossingHeight σ γ ψ = _ from funext (crossingHeight_eq_signed σ γ ψ)]
  apply (hn.fun_div hd (mul_ne_zero ht hc)).congr_deriv
  rw [heightRate, tan_eq_sin_div_cos]
  field_simp
  ring

theorem hasDerivAt_crossingOffset (h : SignedDomain σ γ ψ θ) :
    HasDerivAt (crossingOffset σ γ ψ)
      (sin θ * (1 - cos θ * crossingHeight σ γ ψ θ) / cos (signedAngle σ ψ θ)) θ := by
  have hp := hasDerivAt_signedAngle σ ψ θ
  have ht := (sin_pos_of_mem_Ioo (signedDomain_angles h).2.2).ne'
  have hc := (cos_signedAngle_pos h).ne'
  have hz := (hasDerivAt_sin θ).fun_mul (hasDerivAt_crossingHeight h)
  apply (((hasDerivAt_cos θ).fun_neg.fun_mul hp.cos).fun_add (hz.fun_mul hp.sin)).congr_deriv
  rw [heightRate, tan_eq_sin_div_cos]
  field_simp
  ring_nf
  rw [sin_sq (signedAngle σ ψ θ)]
  ring

end

end DelaunayChains.SignedPotential
