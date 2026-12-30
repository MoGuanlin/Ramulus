import DelaunayChains.SignedPotential.Potential
import DelaunayChains.Interfaces

namespace DelaunayChains.SignedPotential

open ODEModel Interfaces Set Real

noncomputable section

def signVal (σ : Bool) : ℝ := if σ then 1 else -1

def normalAngle (σ : Bool) (ψ θ : ℝ) : ℝ := ψ - signVal σ * sin θ

def signedAngle (σ : Bool) (ψ θ : ℝ) : ℝ := signVal σ * normalAngle σ ψ θ

def crossingHeight (σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  let φ := normalAngle σ ψ θ
  signVal σ * (sin γ - cos θ * sin φ) / (sin θ * cos φ)

def crossingOffset (σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  let p := signedAngle σ ψ θ
  (-cos θ) * cos p + sin θ * crossingHeight σ γ ψ θ * sin p

variable {S : ShootingBounds} (B : BoxBounds S)

def H (σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  L_pi2 - θ + S.C * crossingOffset σ γ ψ θ -
    sin θ * f B (cos θ) (crossingHeight σ γ ψ θ)

variable {σ : Bool} {γ ψ φ θ : ℝ}

theorem abs_signVal (σ : Bool) : |signVal σ| = 1 := by
  cases σ <;> simp [signVal]

theorem signedDomain_iff :
    SignedDomain σ γ ψ θ ↔
      |γ - normalAngle σ ψ θ| < θ ∧ θ < π - |γ + normalAngle σ ψ θ| := Iff.rfl

theorem signedDomain_angles (h : SignedDomain σ γ ψ θ) :
    |γ| < L_pi2 ∧ |normalAngle σ ψ θ| < L_pi2 ∧ θ ∈ Ioo 0 π := by
  obtain ⟨hl, hr⟩ := signedDomain_iff.mp h
  have ht := (abs_nonneg _).trans_lt hl
  have hu := hr.trans_le (sub_le_self _ (abs_nonneg _))
  rw [abs_lt] at hl
  rw [lt_sub_comm, abs_lt] at hr
  refine ⟨?_, ?_, ht, hu⟩ <;> rw [abs_lt, L_pi2] <;> constructor <;> linarith

private theorem sin_lt_fold {a b : ℝ} (ha : |a| < L_pi2)
    (hb : -(π / 2) < b) (hb' : b < π + π / 2) :
    sin a < sin b ↔ a < b ∧ a < π - b := by
  have hm : min b (π - b) ∈ Icc (-(π / 2)) (π / 2) := by
    refine ⟨le_min hb.le (by linarith), min_le_iff.mpr ?_⟩
    rcases le_total b (π / 2) with h | h
    · exact .inl h
    exact .inr (by linarith)
  have hs : sin (min b (π - b)) = sin b := by
    rcases min_choice b (π - b) with h | h <;> rw [h]
    exact sin_pi_sub b
  rw [← hs, strictMonoOn_sin.lt_iff_lt (abs_le.mp ha.le) hm, lt_min_iff]

theorem chord_signs_iff (hγ : |γ| < L_pi2) (hφ : |φ| < L_pi2) (hθ : θ ∈ Ioo 0 π) :
    (|γ - φ| < θ ∧ θ < π - |γ + φ|) ↔
      |sin γ - cos θ * sin φ| < sin θ * cos φ := by
  rw [L_pi2, abs_lt] at hφ
  obtain ⟨ht, hu⟩ := hθ
  have hp := sin_lt_fold (b := θ + φ) hγ (by linarith) (by linarith)
  have hm := sin_lt_fold (a := -γ) (b := θ - φ) (by rwa [abs_neg]) (by linarith) (by linarith)
  rw [sin_add] at hp
  rw [sin_sub, sin_neg] at hm
  rw [lt_sub_comm, abs_lt, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
    exact ⟨by linarith only [hm.mpr ⟨by linarith, by linarith⟩],
      by linarith only [hp.mpr ⟨by linarith, by linarith⟩]⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨_, _⟩ := hm.mp (by linarith only [h₁])
  obtain ⟨_, _⟩ := hp.mp (by linarith only [h₂])
  constructor <;> constructor <;> linarith

theorem crossingHeight_denom_pos (h : SignedDomain σ γ ψ θ) :
    0 < sin θ * cos (normalAngle σ ψ θ) := by
  obtain ⟨_, hφ, hθ⟩ := signedDomain_angles h
  exact mul_pos (sin_pos_of_mem_Ioo hθ) (cos_pos_of_mem_Ioo (abs_lt.mp hφ))

theorem crossingHeight_abs_lt_one (h : SignedDomain σ γ ψ θ) :
    |crossingHeight σ γ ψ θ| < 1 := by
  obtain ⟨hγ, hφ, hθ⟩ := signedDomain_angles h
  have hd := crossingHeight_denom_pos h
  unfold crossingHeight
  dsimp only
  rw [abs_div, abs_mul, abs_signVal, one_mul, abs_of_pos hd, div_lt_one hd]
  exact (chord_signs_iff hγ hφ hθ).mp (signedDomain_iff.mp h)

theorem crossingOffset_eq (h : SignedDomain σ γ ψ θ) :
    crossingOffset σ γ ψ θ = -cos θ * cos (normalAngle σ ψ θ) +
      (sin γ - cos θ * sin (normalAngle σ ψ θ)) * tan (normalAngle σ ψ θ) := by
  obtain ⟨_, hφ, hθ⟩ := signedDomain_angles h
  have ht := (sin_pos_of_mem_Ioo hθ).ne'
  have hc : cos (normalAngle σ ψ θ) ≠ 0 := (cos_pos_of_mem_Ioo (abs_lt.mp hφ)).ne'
  rw [tan_eq_sin_div_cos]
  cases σ <;> simp only [crossingOffset, crossingHeight, signedAngle, signVal,
    Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, sin_neg, cos_neg] <;> field_simp

theorem signedPotential_eq (σ : Bool) (γ ψ θ r : ℝ) :
    r * (L_pi2 - θ - H B σ γ ψ θ) + S.C * (r * crossingOffset σ γ ψ θ) =
      r * sin θ * f B (cos θ) (crossingHeight σ γ ψ θ) := by
  unfold H
  ring

theorem continuousOn_crossingHeight (σ : Bool) (γ ψ : ℝ) :
    ContinuousOn (crossingHeight σ γ ψ) {θ | SignedDomain σ γ ψ θ} := by
  have hφ : Continuous (normalAngle σ ψ) :=
    continuous_const.sub (continuous_const.mul continuous_sin)
  exact (continuous_const.mul (continuous_const.sub
    (continuous_cos.mul (continuous_sin.comp hφ)))).continuousOn.div
    (continuous_sin.mul (continuous_cos.comp hφ)).continuousOn
    fun _ h => (crossingHeight_denom_pos h).ne'

theorem continuousOn_H (σ : Bool) (γ ψ : ℝ) :
    ContinuousOn (H B σ γ ψ) {θ | SignedDomain σ γ ψ θ} := by
  have hp : Continuous (signedAngle σ ψ) :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_sin))
  have hz := continuousOn_crossingHeight σ γ ψ
  have hx : ContinuousOn (crossingOffset σ γ ψ) {θ | SignedDomain σ γ ψ θ} :=
    (continuous_cos.neg.mul (continuous_cos.comp hp)).continuousOn.add
      ((continuous_sin.continuousOn.mul hz).mul (continuous_sin.comp hp).continuousOn)
  have hf := (continuousOn_f B).comp (continuous_cos.continuousOn.prodMk hz)
    fun θ h => ⟨cos_mem_Icc θ, abs_le.mp (crossingHeight_abs_lt_one h).le⟩
  exact ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul hx)).sub
    (continuous_sin.continuousOn.mul hf)

end

end DelaunayChains.SignedPotential
