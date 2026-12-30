import DelaunayDirect.EndRegions.CutTrialExpansion

noncomputable section
namespace DelaunayDirect.EndRegions.Cut

open Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {z x₁ x₂ : ℝ}

lemma rewardFactor_pos (M : MatchingRootBounds) : 0 < 2 * sin (T M) / M.C_circ :=
  div_pos (mul_pos zero_lt_two (sin_pos_on_cap (T_mem_cap M))) (C_pos M)

theorem rewardTerm_ge_cos (hx₁ : x₁ ∈ Icc 0 π) (hx₂ : x₂ ∈ Icc 0 π)
    (hz : z ∈ Icc (-1) 1) :
    2 * sin (T M) * max (cos x₂ - cos x₁) 0 ≤ rewardTerm P z x₁ x₂ := by
  obtain ⟨h₁, h₁'⟩ := max_le_iff.mp (endpoint_rewards_le_W P hx₁ hz (T_mem_cap M))
  obtain ⟨h₂, h₂'⟩ := max_le_iff.mp (endpoint_rewards_le_W P hx₂ hz (T_mem_cap M))
  have h : M.C_circ * max (cos x₂ - cos x₁) 0 ≤
      W P x₁ z (T M) + W P x₂ z (T M) - z + M.C_circ * cos x₂ := by
    rw [mul_max_of_nonneg _ _ (C_pos M).le, mul_zero]
    exact max_le (by linarith only [h₁', h₂]) (by linarith only [h₁, h₂'])
  have hm := mul_le_mul_of_nonneg_left h (rewardFactor_pos M).le
  rwa [← mul_assoc, div_mul_cancel₀ _ (C_pos M).ne'] at hm

lemma rewardTerm_nonneg (hx₁ : x₁ ∈ Icc 0 π) (hx₂ : x₂ ∈ Icc 0 π)
    (hz : z ∈ Icc (-1) 1) : 0 ≤ rewardTerm P z x₁ x₂ :=
  (mul_nonneg (mul_nonneg zero_le_two (sin_pos_on_cap (T_mem_cap M)).le)
    (le_max_right _ _)).trans (rewardTerm_ge_cos P hx₁ hx₂ hz)

theorem B_le_rewards (hx₁ : x₁ ∈ Icc 0 π) (hx₂ : x₂ ∈ Icc 0 π)
    (hz : z ∈ Icc (-1) 1) :
    B P (π - x₁) ≤ W P x₁ z (T M) ∧
      B P x₂ ≤ W P x₂ z (T M) - z + M.C_circ * cos x₂ := by
  have h {x : ℝ} (hx : x ∈ Icc 0 π) :=
    trialReward_le_W P hx hz (T_mem_cap M) (left_mem_Icc.mpr (T_mem_cap M).2)
  constructor
  · rw [← A₁_reflect P x₁ z]
    refine le_trans ?_ (h hx₁)
    rw [trialReward_reflect]
    exact add_le_add_right (A₁_le_trialReward P (π - x₁) (-z) (T M)) _
  have hb := (A₁_le_trialReward P x₂ z (T M)).trans (h hx₂)
  unfold A₁ at hb
  linarith only [hb]

theorem rewardTerm_ge_B (hx₁ : x₁ ∈ Icc 0 π) (hx₂ : x₂ ∈ Icc 0 π)
    (hz : z ∈ Icc (-1) 1) :
    2 * sin (T M) / M.C_circ * (B P (π - x₁) + B P x₂) ≤ rewardTerm P z x₁ x₂ := by
  obtain ⟨h₁, h₂⟩ := B_le_rewards P hx₁ hx₂ hz
  apply mul_le_mul_of_nonneg_left _ (rewardFactor_pos M).le
  linarith only [h₁, h₂]

end DelaunayDirect.EndRegions.Cut
