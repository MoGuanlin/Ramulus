import DelaunayDirect.EndRegions.CutTrialIntegral
import DelaunayDirect.EndRegions.CutTrialRewards

noncomputable section
namespace DelaunayDirect.EndRegions.Cut

open Real Set

variable {M : MatchingRootBounds} {φ x₁ x₂ z : ℝ}

def tiltTerms (M : MatchingRootBounds) (φ x₁ x₂ : ℝ) :=
  sin (φ - T M) * (1 - cos (x₁ - φ)) + sin (φ + T M) * (1 - cos (x₂ - φ))

lemma tiltTerms_shift (M : MatchingRootBounds) (φ θ₁ θ₂ : ℝ) :
    tiltTerms M φ (φ - θ₁) (φ - θ₂) =
      sin (φ - T M) * (1 - cos θ₁) + sin (φ + T M) * (1 - cos θ₂) := by
  rw [tiltTerms, sub_right_comm φ θ₁ φ, sub_right_comm φ θ₂ φ, sub_self,
    zero_sub, zero_sub, cos_neg, cos_neg]

lemma tiltTerms_loss_le (hφ : φ ∈ Ico 0 (T M)) (x₁ x₂ : ℝ) :
    -tiltTerms M φ x₁ x₂ ≤ -sin (φ - T M) * (cos (x₂ - φ) - cos (x₁ - φ)) := by
  unfold tiltTerms
  linarith only [mul_le_mul_of_nonneg_right (outer_weights hφ).1
    (sub_nonneg.mpr (cos_le_one (x₂ - φ)))]

theorem tiltTerms_ordered (hφ : φ ∈ Ico 0 (T M)) (hl : φ ≤ x₁) (hu : x₂ ≤ F M)
    (h : x₁ ≤ x₂) :
    0 ≤ tiltTerms M φ x₁ x₂ ∧
      (tiltTerms M φ x₁ x₂ = 0 → x₁ = x₂ ∧ (0 < φ → x₂ = φ)) := by
  have ha := sub_nonneg.mpr hl
  have hb := (sub_le_self x₂ hφ.1).trans (hu.trans (cuts M).2.2.le)
  have hc := cos_le_cos_of_nonneg_of_le_pi ha hb (sub_le_sub h le_rfl)
  have hw := (outer_weight hφ).1
  have hbnd := tiltTerms_loss_le hφ x₁ x₂
  refine ⟨neg_nonpos.mp (hbnd.trans (mul_nonpos_of_nonneg_of_nonpos hw.le
    (sub_nonpos.mpr hc))), fun he => ?_⟩
  have heq : x₁ = x₂ := by
    rcases h.eq_or_lt with heq | hlt
    · exact heq
    have hs := cos_lt_cos_of_nonneg_of_le_pi ha hb (sub_lt_sub_right hlt φ)
    have hn := hbnd.trans_lt (mul_neg_of_pos_of_neg hw (sub_neg.mpr hs))
    rw [he, neg_zero] at hn
    exact (lt_irrefl _ hn).elim
  subst x₁
  refine ⟨rfl, fun hp => ?_⟩
  rcases hl.eq_or_lt with heq | hlt
  · exact heq.symm
  have hs := cos_lt_cos_of_nonneg_of_le_pi le_rfl hb (sub_pos.mpr hlt)
  rw [cos_zero] at hs
  have hw' := (outer_weights hφ).2 hp
  rw [tiltTerms, ← add_mul] at he
  exact ((mul_pos (show 0 < sin (φ - T M) + sin (φ + T M) by linarith only [hw'])
    (sub_pos.mpr hs)).ne' he).elim

theorem tiltTerms_loss_lt (hφ : φ ∈ Ico 0 (T M)) (hl : φ ≤ x₂) (hu : x₁ ≤ F M)
    (h : x₂ < x₁) :
    -tiltTerms M φ x₁ x₂ < 2 * sin (T M) * (cos x₂ - cos x₁) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hl)
    ((sub_le_self x₁ hφ.1).trans (hu.trans (cuts M).2.2.le)) (sub_le_sub h.le le_rfl)
  exact (tiltTerms_loss_le hφ x₁ x₂).trans_lt
    ((mul_le_mul_of_nonneg_right (outer_weight hφ).2 (sub_nonneg.mpr hc)).trans_lt
      (shifted_cos_drop_lt hφ hl hu h))

variable (P : ProfileBounds M)

lemma rewardTerm_pos (hx₁ : x₁ ∈ Icc 0 π) (hx₂ : x₂ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (h : T M < x₁ ∨ x₂ < F M) : 0 < rewardTerm P z x₁ x₂ := by
  have hb : -bCap ≤ 0 := by norm_num [bCap]
  have h₁ := hb.trans (sub_nonneg.mpr hx₁.2)
  have h₂ := hb.trans hx₂.1
  refine (mul_pos (rewardFactor_pos M) ?_).trans_le (rewardTerm_ge_B P hx₁ hx₂ hz)
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (B_pos P ⟨h₁, sub_lt_sub_left h π⟩) (B_nonneg P h₂)
  exact add_pos_of_nonneg_of_pos (B_nonneg P h₁) (B_pos P ⟨h₂, h⟩)

theorem outer_gain_pos (hφ : φ ∈ Ico 0 (T M)) (hz : z ∈ Icc (-1) 1)
    (h₁ : x₁ ∈ Icc φ (F M)) (h₂ : x₂ ∈ Icc φ (F M)) :
    0 < tiltTerms M φ x₁ x₂ + rewardTerm P z x₁ x₂ := by
  have hsub := Icc_subset_Icc hφ.1 (cuts M).2.2.le
  have hx₁ := hsub h₁
  have hx₂ := hsub h₂
  rcases le_or_gt x₁ x₂ with h | h
  · obtain ⟨ht, he⟩ := tiltTerms_ordered hφ h₁.1 h₂.2 h
    rcases ht.eq_or_lt with heq | hp
    · obtain ⟨he₁, he₂⟩ := he heq.symm
      refine add_pos_of_nonneg_of_pos ht (rewardTerm_pos P hx₁ hx₂ hz ?_)
      rcases hφ.1.eq_or_lt with _ | hpos
      · rw [he₁]
        exact (lt_or_ge (T M) x₂).imp_right fun ht => ht.trans_lt (cuts M).2.1
      exact Or.inr ((he₂ hpos).trans_lt (hφ.2.trans (cuts M).2.1))
    exact add_pos_of_pos_of_nonneg hp (rewardTerm_nonneg P hx₁ hx₂ hz)
  have hb := mul_le_mul_of_nonneg_left (le_max_left (cos x₂ - cos x₁) 0)
    (mul_nonneg zero_le_two (sin_pos_on_cap (T_mem_cap M)).le)
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp ((tiltTerms_loss_lt hφ h₂.1 h₁.2 h).trans_le
    (hb.trans (rewardTerm_ge_cos P hx₁ hx₂ hz)))

end DelaunayDirect.EndRegions.Cut
