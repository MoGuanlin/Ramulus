import DelaunayDirect.EndRegions.ClosedTrial
import DelaunayDirect.EndRegions.TiltPersistence
import DelaunayDirect.EndRegions.TiltApex

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Real Set Topology

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z ω θ a b t : ℝ}

lemma lowerAngle_mem_pi (ht : t ∈ Ioc 0 (T M)) : t ∈ Ioo 0 π :=
  ⟨ht.1, ht.2.trans_lt ((cuts M).2.1.trans (cuts M).2.2)⟩

lemma IsClosedTrial.tiltInterval_subset {s r : PhysState} (h : IsClosedTrial s r) :
    tiltInterval r ⊆ tiltInterval s := by
  cases h with
  | mk _ _ hab _ =>
    exact Icc_subset_Icc (min_le_min le_rfl (sub_le_sub (add_le_add_right hab _) le_rfl))
      (max_le_max le_rfl (sub_le_sub_left hab _))

lemma cot_antitone : AntitoneOn cot (Ioo 0 π) := by
  intro a ha b hb hab
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    div_le_div_iff₀ (sin_pos_of_pos_of_lt_pi hb.1 hb.2) (sin_pos_of_pos_of_lt_pi ha.1 ha.2)]
  have h := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab)
    ((sub_le_self b ha.1.le).trans hb.2.le)
  rw [sin_sub] at h
  linarith only [h]

theorem trialI_tiltObjective (φ z ω θ : ℝ) (ht : t ∈ Ioo 0 π) :
    trialI M.C_circ (fun s => tiltObjective P s θ) (trialPoint φ z ω t) =
      -z + M.C_circ * cos (φ - θ) + 2 * W P (φ - θ) z t +
        M.C_circ * (1 - cos θ) * sin φ * cot t - M.C_circ * ω * sin φ * sin θ := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  simp only [trialI, trialPoint, tiltObjective, K₀, convertReward, mul_div_cancel_right₀ _ hs.ne',
    sin_sub, cot_eq_cos_div_sin]
  field_simp
  ring

theorem tiltObjective_trial (hp : IsTrialData φ z ω) (ha : a ∈ Ioc 0 (T M))
    (hb : b ∈ Ioc 0 (T M)) (hab : a ≤ b) (hθ : θ ∈ tiltInterval (trialPoint φ z ω b)) :
    trialI M.C_circ (fun s => tiltObjective P s θ) (trialPoint φ z ω b) ≤
      trialI M.C_circ (fun s => tiltObjective P s θ) (trialPoint φ z ω a) := by
  have h₁ := lowerAngle_mem_pi ha
  have h₂ := lowerAngle_mem_pi hb
  have hθ' := (IsClosedTrial.mk hp ha.1 hab h₂.2).tiltInterval_subset hθ
  have hx : φ - θ ∈ Icc 0 π := (hp.closed (Ioo_subset_Icc_self h₁)).tilt_phi_mem hθ'
  have hw := W_antitone_trial P hx hp.hz (lowerAngle_mem_cap ha) (lowerAngle_mem_cap hb) hab
  have hc := mul_nonneg (mul_nonneg (C_pos M).le (sub_nonneg.mpr (cos_le_one θ)))
    (sin_nonneg_of_mem_Icc hp.hφ)
  rw [trialI_tiltObjective P _ _ _ _ h₂, trialI_tiltObjective P _ _ _ _ h₁]
  exact sub_le_sub (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hw zero_le_two) _)
    (mul_le_mul_of_nonneg_left (cot_antitone h₁ h₂ hab) hc)) le_rfl

lemma trialI_Kminus_continuousOn (hp : IsTrialData φ z ω) :
    ContinuousOn (trialI M.C_circ (Kminus P) ∘ trialPoint φ z ω) (Ioc 0 (T M)) := by
  have hm : MapsTo (coordsOfState ∘ trialPoint φ z ω) (Ioc 0 (T M)) (lowerDomain M) :=
    fun _ ht => ⟨hp.closed (Ioo_subset_Icc_self (lowerAngle_mem_pi ht)), ht.2⟩
  have hk := (Kminus_continuousOn P).comp' (continuous_trialPoint φ z ω).continuousOn hm
  simp only [Function.comp_apply, stateOfCoords_coordsOfState] at hk
  change ContinuousOn (fun t => (t - P_pi2 + Kminus P (trialPoint φ z ω t) +
    M.C_circ * cos t * sin φ) / sin t) _
  exact (((continuousOn_id.sub continuousOn_const).add hk).add
    ((continuousOn_const.mul continuous_cos.continuousOn).mul continuousOn_const)).div
      continuous_sin.continuousOn (fun _ ht => (sin_pos_on_cap (lowerAngle_mem_cap ht)).ne')

theorem EndRegionBounds.Kminus_trial_local {P : ProfileBounds M}
    (cert : EndRegionBounds M P) (hp : IsTrialData φ z ω) (ht : t ∈ Ioo 0 (T M)) :
    ∀ᶠ b in 𝓝[>] t, trialI M.C_circ (Kminus P) (trialPoint φ z ω b) ≤
      trialI M.C_circ (Kminus P) (trialPoint φ z ω t) := by
  have ht' := Ioo_subset_Ioc_self ht
  have hs := hp.closed (Ioo_subset_Icc_self (lowerAngle_mem_pi ht'))
  obtain ⟨θ, hθ, _, he⟩ := Kminus_attained P hs ht'
  have hkeep := cert.minimizing_tilt_persists hs ht hθ he
  filter_upwards [Ioo_mem_nhdsGT ht.2, eventually_nhdsWithin_of_eventually_nhds hkeep] with b hb hbθ
  have hb' : b ∈ Ioc 0 (T M) := ⟨ht.1.trans hb.1, hb.2.le⟩
  have hr := hp.closed (Ioo_subset_Icc_self (lowerAngle_mem_pi hb'))
  have hθ' := hbθ (trialPoint φ z ω b) rfl rfl
  have h := tiltObjective_trial P hp ht' hb' hb.1.le hθ'
  have h₁ := trialI_mono (C := M.C_circ) (K := Kminus P) (L := fun s => tiltObjective P s θ)
    hr.ht (Kminus_le_tiltObjective P hr hb' hθ')
  have h₂ := trialI_mono (C := M.C_circ) (K := fun s => tiltObjective P s θ) (L := Kminus P)
    hs.ht he.le
  exact h₁.trans (h.trans h₂)

end DelaunayDirect.EndRegions
