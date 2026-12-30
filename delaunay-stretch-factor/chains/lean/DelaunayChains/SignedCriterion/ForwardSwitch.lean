import DelaunayChains.SignedCriterion.GateCoordinates

namespace DelaunayChains.SignedCriterion
open Real Set Interfaces ODEModel

variable {θ θ' J γ ψ : ℝ} {σ τ : Bool}

theorem sin_change_lt (ha : 0 ≤ θ) (hb : θ' ≤ π) (hlt : θ < θ') :
    |sin θ' - sin θ| < θ' - θ := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope sin cos hlt continuous_sin.continuousOn
    (fun t _ => hasDerivAt_sin t)
  have hc₀ := ha.trans_lt hc.1
  have hcπ := hc.2.trans_le hb
  have h : |cos c| < 1 := by
    rw [abs_lt]
    constructor
    · simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hc₀.le le_rfl hcπ
    · simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl hcπ.le hc₀
  rwa [he, abs_div, abs_of_pos (sub_pos.mpr hlt), div_lt_one (sub_pos.mpr hlt)] at h

theorem strictMonoOn_sub_sin : StrictMonoOn (fun t => t - sin t) (Icc 0 π) := by
  intro a ha b hb hab
  linarith only [(abs_lt.mp (sin_change_lt ha.1 hb.2 hab)).2]

theorem strictMonoOn_add_sin : StrictMonoOn (fun t => t + sin t) (Icc 0 π) := by
  intro a ha b hb hab
  linarith only [(abs_lt.mp (sin_change_lt ha.1 hb.2 hab)).1]

theorem existsUnique_forwardSwitch (hθ : θ ∈ Ioo 0 π) : ∃! J, IsSwitchForward θ J := by
  have hπ : θ + sin θ < π := by
    simpa only [sin_pi, add_zero] using
      strictMonoOn_add_sin (Ioo_subset_Icc_self hθ) (right_mem_Icc.mpr pi_pos.le) hθ.2
  have hm : θ + sin θ ∈ Ioo (θ - sin θ) (π - sin π) := by
    rw [sin_pi, sub_zero]
    exact ⟨by linarith only [sin_pos_of_mem_Ioo hθ], hπ⟩
  obtain ⟨J, hJ, he⟩ := intermediate_value_Ioo hθ.2.le
    (continuous_id'.sub continuous_sin).continuousOn hm
  refine ⟨J, ⟨hJ.1, hJ.2, he⟩, ?_⟩
  rintro K ⟨hK, hKπ, heK⟩
  exact strictMonoOn_sub_sin.injOn ⟨(hθ.1.trans hK).le, hKπ.le⟩
    ⟨(hθ.1.trans hJ.1).le, hJ.2.le⟩ (heK.trans he.symm)

theorem forwardSwitch_le_iff (hθ : θ ∈ Ioo 0 π) (hJ : IsSwitchForward θ J)
    (hθ' : θ' ∈ Ioo 0 π) : J ≤ θ' ↔ sin θ' + sin θ ≤ θ' - θ := by
  rw [← strictMonoOn_sub_sin.le_iff_le ⟨(hθ.1.trans hJ.1).le, hJ.2.1.le⟩
    (Ioo_subset_Icc_self hθ')]
  simp only [hJ.2.2]
  constructor <;> intro h <;> linarith only [h]

theorem same_sign_order_lt (σ : Bool) (ψ : ℝ) (hθ : θ ∈ Ioo 0 π) (hθ' : θ' ∈ Ioo 0 π)
    (hlt : θ < θ') :
    |(ψ - signValue σ * sin θ') - (ψ - signValue σ * sin θ)| < θ' - θ := by
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_signValue, one_mul]
  exact sin_change_lt hθ.1.le hθ'.2.le hlt

theorem opposite_sign_change (σ : Bool) (ψ : ℝ) (hθ : θ ∈ Ioo 0 π) (hθ' : θ' ∈ Ioo 0 π) :
    |(ψ - signValue (!σ) * sin θ') - (ψ - signValue σ * sin θ)| = sin θ' + sin θ := by
  have hn : signValue (!σ) = -signValue σ := by cases σ <;> simp [signValue]
  rw [hn, neg_mul, sub_neg_eq_add, add_sub_sub_cancel, ← mul_add, abs_mul, abs_signValue,
    one_mul, abs_of_pos (add_pos (sin_pos_of_mem_Ioo hθ') (sin_pos_of_mem_Ioo hθ))]

theorem switch_order_eq (σ : Bool) (ψ : ℝ) (hθ : θ ∈ Ioo 0 π) (hJ : IsSwitchForward θ J) :
    |(ψ - signValue (!σ) * sin J) - (ψ - signValue σ * sin θ)| = J - θ := by
  rw [opposite_sign_change σ ψ hθ ⟨hθ.1.trans hJ.1, hJ.2.1⟩]
  linarith only [hJ.2.2]

theorem signedDomain_switch (hs : SignedDomain σ γ ψ θ) (hs' : SignedDomain (!σ) γ ψ θ')
    (hJ : IsSwitchForward θ J) (hle : J ≤ θ') : SignedDomain (!σ) γ ψ J := by
  have hθ := (signedDomain_bounds hs).2.2
  have hθ' := (signedDomain_bounds hs').2.2
  have hJ' : J ∈ Ioo 0 π := ⟨hθ.1.trans hJ.1, hJ.2.1⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp (switch_order_eq σ ψ hθ hJ).le
  have hrest : |(ψ - signValue (!σ) * sin θ') - (ψ - signValue (!σ) * sin J)| ≤ θ' - J := by
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    · exact (same_sign_order_lt (!σ) ψ hJ' hθ' hlt).le
  obtain ⟨h₃, h₄⟩ := abs_le.mp hrest
  rw [signedDomain_iff_positions] at hs hs' ⊢
  obtain ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ := hs
  obtain ⟨⟨_, ha'⟩, ⟨_, hb'⟩⟩ := hs'
  exact ⟨⟨by linarith only [ha, h₂], by linarith only [ha', h₄]⟩,
    ⟨by linarith only [hb, h₁], by linarith only [hb', h₃]⟩⟩

theorem H_le_of_ordered {U : ℝ} (crit : SignedPotentialCriterion U)
    (hs : SignedDomain σ γ ψ θ) (hs' : SignedDomain τ γ ψ θ')
    (ho : |(ψ - signValue τ * sin θ') - (ψ - signValue σ * sin θ)| ≤ θ' - θ) :
    crit.H σ γ ψ θ ≤ crit.H τ γ ψ θ' := by
  by_cases he : τ = σ
  · subst τ
    exact crit.one_sign _ _ _ _ _ hs hs' (sub_nonneg.mp ((abs_nonneg _).trans ho))
  have ht : τ = !σ := by cases τ <;> cases σ <;> simp_all
  subst τ
  have hθ := (signedDomain_bounds hs).2.2
  have hθ' := (signedDomain_bounds hs').2.2
  obtain ⟨J, hJ, _⟩ := existsUnique_forwardSwitch hθ
  rw [opposite_sign_change σ ψ hθ hθ'] at ho
  have hle := (forwardSwitch_le_iff hθ hJ hθ').mpr ho
  have hmid := signedDomain_switch hs hs' hJ hle
  exact (crit.change_sign _ _ _ _ _ hθ.1 hθ.2 hJ hs hmid).trans
    (crit.one_sign _ _ _ _ _ hmid hs' hle)

end DelaunayChains.SignedCriterion
