import DelaunayDirect.EndRegions.CutTrialGain

noncomputable section
namespace DelaunayDirect.EndRegions.Cut

open DirectModel Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z θ₁ θ₂ : ℝ}

lemma height_one (φ z t : ℝ) : (trialPoint φ z 1 t).h = cos (φ - t) := by
  simp only [trialPoint, one_mul, cos_sub]

lemma height_neg_one (φ z t : ℝ) : (trialPoint φ z (-1) t).h = cos (φ + t) := by
  simp only [trialPoint, neg_mul, one_mul, cos_add, sub_eq_add_neg]

lemma tiltObjective_one (φ z θ : ℝ) :
    tiltObjective P (trialPoint φ z 1 (T M)) θ =
      P_pi2 - T M - z * sin (T M) - M.C_circ * sin (φ - T M) * cos θ +
        2 * sin (T M) * W P (φ - θ) z (T M) := by
  rw [tiltObjective, height_one]
  simp only [trialPoint, mul_div_cancel_right₀ _ (sin_pos_on_cap (T_mem_cap M)).ne',
    K₀, convertReward]
  rw [sub_right_comm φ θ (T M), sin_sub (φ - T M) θ]
  ring

lemma tiltObjective_neg_one (φ z θ : ℝ) :
    tiltObjective P (trialPoint φ z (-1) (T M)) θ =
      P_pi2 - T M - z * sin (T M) - M.C_circ * sin (φ + T M) * cos θ +
        2 * sin (T M) * (W P (φ - θ) z (T M) + M.C_circ * cos (φ - θ)) := by
  have h : sin (φ - θ + T M) - sin (φ - θ - T M) = 2 * sin (T M) * cos (φ - θ) := by
    rw [sin_add, sin_sub (φ - θ) (T M)]
    ring
  rw [show φ - θ + T M = φ + T M - θ by ring, sin_sub (φ + T M) θ] at h
  rw [tiltObjective, height_neg_one]
  simp only [trialPoint, mul_div_cancel_right₀ _ (sin_pos_on_cap (T_mem_cap M)).ne',
    K₀, convertReward]
  linear_combination M.C_circ * h

def rewardTerm (z x₁ x₂ : ℝ) :=
  2 * sin (T M) / M.C_circ *
    (W P x₁ z (T M) + W P x₂ z (T M) - z + M.C_circ * cos x₂)

theorem trialGain_of_minima
    (h₁ : tiltObjective P (trialPoint φ z 1 (T M)) θ₁ = Kminus P (trialPoint φ z 1 (T M)))
    (h₂ : tiltObjective P (trialPoint φ z (-1) (T M)) θ₂ =
      Kminus P (trialPoint φ z (-1) (T M))) :
    sin (T M) / M.C_circ * trialGain P φ z 1 =
      sin (φ - T M) * (1 - cos θ₁) + sin (φ + T M) * (1 - cos θ₂) +
        rewardTerm P z (φ - θ₁) (φ - θ₂) := by
  have hs : 2 * sin φ * cos (T M) = sin (φ - T M) + sin (φ + T M) := by
    rw [sin_sub, sin_add]
    ring
  rw [div_mul_eq_mul_div, sin_mul_trialGain, ← h₁, ← h₂, tiltObjective_one,
    tiltObjective_neg_one, rewardTerm]
  have hc := (C_pos M).ne'
  field_simp
  linear_combination M.C_circ * hs

theorem trialGain_one_eq (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) :
    ∃ θ₁ ∈ tiltInterval (trialPoint φ z 1 (T M)),
    ∃ θ₂ ∈ tiltInterval (trialPoint φ z (-1) (T M)),
      sin (T M) / M.C_circ * trialGain P φ z 1 =
        sin (φ - T M) * (1 - cos θ₁) + sin (φ + T M) * (1 - cos θ₂) +
          rewardTerm P z (φ - θ₁) (φ - θ₂) := by
  have hs (w : ℝ) (hw : w ∈ Icc (-1) 1) :=
    closed_at_T M (φ := φ) (z := z) ⟨hφ, hz, hw⟩
  obtain ⟨θ₁, ht₁, _, h₁⟩ := Kminus_attained P (hs 1 (by norm_num)) (T_mem_lower M)
  obtain ⟨θ₂, ht₂, _, h₂⟩ := Kminus_attained P (hs (-1) (by norm_num)) (T_mem_lower M)
  exact ⟨θ₁, ht₁, θ₂, ht₂, trialGain_of_minima P h₁ h₂⟩

end DelaunayDirect.EndRegions.Cut
