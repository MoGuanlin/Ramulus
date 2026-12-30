import DelaunayDirect.EndRegions.CutTrialOuter

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

lemma reflectY_trialPoint (φ z ω t : ℝ) :
    reflectY (trialPoint φ z ω t) = trialPoint (π - φ) (-z) (-ω) t := by
  simp only [reflectY, trialPoint, cos_pi_sub, sin_pi_sub, neg_mul, neg_add]

namespace Cut

variable {M : MatchingRootBounds} {φ z ω θ θ₁ θ₂ : ℝ}

lemma tilt_error_pos (hθ : |θ| ≤ π) (hne : θ ≠ 0) : 0 < 1 - cos θ := by
  have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ (abs_pos.mpr hne)
  simpa only [cos_abs, cos_zero, sub_pos] using h

theorem tiltTerms_middle (hφ : φ ∈ Ico (T M) (F M)) (h₁ : |θ₁| ≤ π) (h₂ : |θ₂| ≤ π) :
    0 ≤ tiltTerms M φ (φ - θ₁) (φ - θ₂) ∧
      (tiltTerms M φ (φ - θ₁) (φ - θ₂) = 0 → θ₂ = 0 ∧ (T M < φ → θ₁ = 0)) := by
  have ht := (T_mem_cap M).1
  have hu := (sub_le_self φ ht.le).trans_lt (hφ.2.trans (cuts M).2.2)
  have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hφ.1) hu.le
  have hv := sin_pos_of_pos_of_lt_pi (add_pos (ht.trans_le hφ.1) ht)
    (lt_sub_iff_add_lt.mp hφ.2)
  have ha := mul_nonneg hs (sub_nonneg.mpr (cos_le_one θ₁))
  have hb := mul_nonneg hv.le (sub_nonneg.mpr (cos_le_one θ₂))
  rw [tiltTerms_shift]
  refine ⟨add_nonneg ha hb, fun he => ⟨?_, fun hmid => ?_⟩⟩
  · by_contra hn
    exact (add_pos_of_nonneg_of_pos ha (mul_pos hv (tilt_error_pos h₂ hn))).ne' he
  by_contra hn
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hmid) hu
  exact (add_pos_of_pos_of_nonneg (mul_pos hp (tilt_error_pos h₁ hn)) hb).ne' he

lemma outer_shift_mem (hφ : φ < T M) (hθ : θ ∈ tiltInterval (trialPoint φ z ω (T M))) :
    φ - θ ∈ Icc φ (F M) := by
  have h := mem_tiltInterval_iff.mp hθ
  change φ - θ ∈ Icc (min φ (T M)) (max φ (F M)) at h
  rwa [min_eq_left hφ.le, max_eq_right (hφ.trans (cuts M).2.1).le] at h

variable (P : ProfileBounds M)

theorem middle_gain_pos (hp : IsTrialData φ z ω) (hφ : φ ∈ Ico (T M) (F M))
    (h₁ : θ₁ ∈ tiltInterval (trialPoint φ z 1 (T M)))
    (h₂ : θ₂ ∈ tiltInterval (trialPoint φ z (-1) (T M))) :
    0 < tiltTerms M φ (φ - θ₁) (φ - θ₂) + rewardTerm P z (φ - θ₁) (φ - θ₂) := by
  have hs := closed_at_T M hp
  have hx₁ : φ - θ₁ ∈ Icc 0 π := hs.tilt_phi_mem h₁
  have hx₂ : φ - θ₂ ∈ Icc 0 π := hs.tilt_phi_mem h₂
  obtain ⟨ht, he⟩ := tiltTerms_middle hφ (hs.abs_tilt_le_pi h₁) (hs.abs_tilt_le_pi h₂)
  rcases ht.eq_or_lt with heq | hpos
  · obtain ⟨he₂, he₁⟩ := he heq.symm
    refine add_pos_of_nonneg_of_pos ht ?_
    rcases hφ.1.eq_or_lt with _ | hmid
    · exact rewardTerm_pos P hx₁ hx₂ hp.hz (Or.inr (by rw [he₂, sub_zero]; exact hφ.2))
    rw [he₁ hmid, he₂, sub_zero]
    have hb₁ := B_pos P (x := π - φ) ⟨(cuts M).1.le.trans (lt_sub_comm.mp hφ.2).le,
      sub_lt_sub_left hmid π⟩
    have hb₂ := B_pos P ⟨(cuts M).1.le.trans hφ.1, hφ.2⟩
    exact (mul_pos (rewardFactor_pos M) (add_pos hb₁ hb₂)).trans_le
      (rewardTerm_ge_B P hp.hφ hp.hφ hp.hz)
  exact add_pos_of_pos_of_nonneg hpos (rewardTerm_nonneg P hx₁ hx₂ hp.hz)

theorem trialGain_reflectY (hp : IsTrialData φ z ω) :
    trialGain P (π - φ) (-z) ω = trialGain P φ z ω := by
  have hf : F M ∈ Icc 0 π :=
    ⟨((T_mem_cap M).1.trans (cuts M).2.1).le, (cuts M).2.2.le⟩
  rw [← trialGain_neg P (π - φ) (-z), trialGain, trialGain, ← reflectY_trialPoint,
    ← reflectY_trialPoint, Iend_reflectY P (closed_at_T M hp), Iend_reflectY P (hp.closed hf)]

theorem trialGain_pos_of_lt_F (hp : IsTrialData φ z ω) (hf : φ < F M) :
    0 < trialGain P φ z ω := by
  refine lt_of_lt_of_le ?_ (trialGain_one_le P hp)
  obtain ⟨θ₁, h₁, θ₂, h₂, he⟩ := trialGain_one_eq P hp.hφ hp.hz
  refine pos_of_mul_pos_right ?_ (div_pos (sin_pos_on_cap (T_mem_cap M)) (C_pos M)).le
  rw [he, ← tiltTerms_shift]
  rcases lt_or_ge φ (T M) with h | h
  · exact outer_gain_pos P ⟨hp.hφ.1, h⟩ hp.hz (outer_shift_mem h h₁) (outer_shift_mem h h₂)
  exact middle_gain_pos P hp ⟨h, hf⟩ h₁ h₂

theorem trialGain_pos (hp : IsTrialData φ z ω) : 0 < trialGain P φ z ω := by
  rcases lt_or_ge φ (F M) with hf | hf
  · exact trialGain_pos_of_lt_F P hp hf
  rw [← trialGain_reflectY P hp]
  exact trialGain_pos_of_lt_F P ⟨reflect_phi hp.hφ, reflect_label hp.hz, hp.hω⟩
    ((sub_le_comm.mp hf).trans_lt (cuts M).2.1)

end Cut
end DelaunayDirect.EndRegions
