import DelaunayDirect.MediumAngles.EndContinuity
import DelaunayDirect.MediumAngles.TrialSupport

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ t h θ u : ℝ}

private theorem abs_height_mul_cos_lt_one (hc : ClosedAngles φ t h)
    (hθ : |θ| ∈ Ioo 0 π) : |h * cos θ| < 1 := by
  have hh : |h| ≤ 1 := abs_le.mpr
    ⟨(neg_one_le_cos _).trans hc.2.2.1, hc.2.2.2.trans (cos_le_one _)⟩
  have hl := cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  have hu := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  rw [cos_pi, cos_abs] at hl
  rw [cos_zero, cos_abs] at hu
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans_lt (abs_lt.mpr ⟨hl, hu⟩)

private theorem end_width (ht : t ≤ T M) : t < π - t :=
  (ht.trans_lt (T_lt_F M)).trans_le (sub_le_sub_left ht π)

theorem endCost_not_min_at_t (hc : ClosedAngles φ t h) (ht : t ∈ Ioo 0 (T M))
    (hp : t < φ) : ¬IsMinOn (endCost P φ t h) (Icc t (π - t)) t := by
  have hθ : |φ - t| ∈ Ioo 0 π := by
    rw [abs_of_pos (sub_pos.mpr hp)]
    exact ⟨sub_pos.mpr hp, (sub_lt_self _ ht.1).trans_le hc.1.2⟩
  have hh := (abs_lt.mp (abs_height_mul_cos_lt_one hc hθ)).2
  have hd := (endCost_left_deriv P φ t h ht.2.le).hasDerivAt (Iic_mem_nhds ht.2)
  rw [sub_self, cos_zero] at hd
  intro hm
  have hn := right_deriv_nonneg_at_min (end_width ht.2.le) hm hd.hasDerivWithinAt
  exact hn.not_gt (mul_neg_of_pos_of_neg (C_pos M) (by linarith only [hh]))

theorem endCost_not_min_at_pi_sub (hc : ClosedAngles φ t h) (ht : t ∈ Ioo 0 (T M))
    (hp : φ < π - t) : ¬IsMinOn (endCost P φ t h) (Icc t (π - t)) (π - t) := by
  have hθ : |φ - (π - t)| ∈ Ioo 0 π := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hp)]
    exact ⟨sub_pos.mpr hp, (sub_le_self _ hc.1.1).trans_lt (sub_lt_self _ ht.1)⟩
  have hh := (abs_lt.mp (abs_height_mul_cos_lt_one hc hθ)).1
  have hf : F M < π - t := sub_lt_sub_left ht.2 π
  have hd := (endCost_right_deriv P φ t h hf.le).hasDerivAt (Ici_mem_nhds hf)
  rw [sub_add_cancel, cos_pi, neg_neg] at hd
  intro hm
  have hn := left_deriv_nonpos_at_min ⟨end_width ht.2.le, le_rfl⟩ hm hd.hasDerivWithinAt
  exact hn.not_gt (mul_pos (C_pos M) (by linarith only [hh]))

theorem endTiltCost_eq_endCost (φ t h θ : ℝ) :
    endTiltCost M (G P) φ t h θ = endCost P φ t h (φ - θ) := by
  rw [endTiltCost, untiltedK_saturation, endCost, sub_sub_cancel]

theorem endTilt_min_persists (hc : ClosedAngles φ t h) (ht : t ∈ Ioo 0 (T M))
    (hθ : θ ∈ tiltInterval φ t) (hm : IsMinOn (endTiltCost M (G P) φ t h) (tiltInterval φ t) θ) :
    ∀ᶠ w in 𝓝[>] t, θ ∈ tiltInterval φ w := by
  have hr : IsMinOn (endCost P φ t h) (Icc t (π - t)) (φ - θ) := by
    intro y hy
    have hy' : φ - y ∈ tiltInterval φ t :=
      ⟨(min_le_right ..).trans (by linarith only [hy.2]),
        (sub_le_sub_left hy.1 _).trans (le_max_right ..)⟩
    have ha : endTiltCost M (G P) φ t h θ ≤ endTiltCost M (G P) φ t h (φ - y) := hm hy'
    rw [endTiltCost_eq_endCost, endTiltCost_eq_endCost, sub_sub_cancel] at ha
    exact ha
  rcases lt_trichotomy θ 0 with hn | rfl | hp
  · have h := (min_le_iff.mp hθ.1).resolve_left hn.not_ge
    have hs : φ - θ < π - t := by
      refine lt_of_le_of_ne (by linarith only [h]) fun he => ?_
      rw [he] at hr
      exact endCost_not_min_at_pi_sub P hc ht (by linarith only [he, hn]) hr
    filter_upwards [Ioo_mem_nhdsGT (lt_sub_comm.mp hs)] with w hw
    exact ⟨(min_le_right ..).trans (by linarith only [hw.2]), hn.le.trans (le_max_left ..)⟩
  · exact Eventually.of_forall fun w => zero_mem_tiltInterval φ w
  · have h := (le_max_iff.mp hθ.2).resolve_left hp.not_ge
    have hs : t < φ - θ := by
      refine lt_of_le_of_ne (le_sub_comm.mp h) fun he => ?_
      rw [← he] at hr
      exact endCost_not_min_at_t P hc ht (by linarith only [he, hp]) hr
    filter_upwards [Ioo_mem_nhdsGT hs] with w hw
    exact ⟨(min_le_left ..).trans hp.le, (le_sub_comm.mp hw.2.le).trans (le_max_right ..)⟩

def endTiltI (φ u θ t : ℝ) : ℝ :=
  (t - P_pi2 + endTiltCost M (G P) φ t (trialHeight φ u t) θ +
    M.C_circ * cos t * sin φ) / sin t

theorem endTiltI_raw (φ u θ : ℝ) (hs : sin t ≠ 0) :
    endTiltI P φ u θ t =
      -1 + M.C_circ * cos (φ - θ) + 2 * G P (φ - θ) +
      M.C_circ * (1 - cos θ) * sin φ * cot t - M.C_circ * u * sin θ := by
  have he := tiltI_raw P φ u (φ - θ) hs
  rw [tiltI, rawLoss, sub_sub_cancel] at he
  rw [endTiltI, endTiltCost, untiltedK_saturation, he, G]
  ring

theorem endTiltI_antitone (hφ : φ ∈ Icc 0 π) (u θ : ℝ) :
    AntitoneOn (endTiltI P φ u θ) (Ioo 0 π) := by
  intro x hx y hy hxy
  rw [endTiltI_raw P φ u θ (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne',
    endTiltI_raw P φ u θ (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']
  have hn := rawLoss_nonneg (C_pos M).le hφ (φ - θ)
  rw [rawLoss, sub_sub_cancel] at hn
  exact sub_le_sub_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (cot_antitone hx hy hxy) hn) _) _

theorem lower_subset_open (M : MatchingRootBounds) : Ioc 0 (T M) ⊆ Ioo 0 π :=
  Ioc_subset_Ioo_right ((T_acute M).2.trans (half_lt_self pi_pos))

private theorem lower_trial_closed (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Ioc 0 (T M)) : ClosedAngles φ t (trialHeight φ u t) :=
  ((closedPriced_iff _).mp (trialPoint_closed hφ hu
    (Ioo_subset_Icc_self (lower_subset_open M ht)))).1

theorem KLower_trial_le_tilt (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Ioc 0 (T M)) (hθ : θ ∈ tiltInterval φ t) :
    priceI M.C_circ (KLower P) (trialPoint φ u t) ≤ endTiltI P φ u θ t := by
  have hm := KLower_isLeast_tilt P (p := trialPoint φ u t) (lower_trial_closed hφ hu ht) ht.2
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (lower_subset_open M ht).2
  exact div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add_right (hm.2 (mem_image_of_mem _ hθ)) _) _) hs.le

theorem KLower_trial_eventually_le (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Ioo 0 (T M)) :
    ∀ᶠ w in 𝓝[>] t, priceI M.C_circ (KLower P) (trialPoint φ u w) ≤
      priceI M.C_circ (KLower P) (trialPoint φ u t) := by
  have ht' := Ioo_subset_Ioc_self ht
  have hc := lower_trial_closed hφ hu ht'
  have hm := KLower_isLeast_tilt P (p := trialPoint φ u t) hc ht.2.le
  obtain ⟨θ, hθ, he⟩ := hm.1
  have ha := endTilt_min_persists P hc ht hθ
    (fun _ hy => he.trans_le (hm.2 (mem_image_of_mem _ hy)))
  have heq : endTiltI P φ u θ t = priceI M.C_circ (KLower P) (trialPoint φ u t) := by
    dsimp only [trialPoint] at he
    rw [endTiltI, he]
    rfl
  filter_upwards [Ioo_mem_nhdsGT ht.2, ha] with w hw hwθ
  have hw' : w ∈ Ioc 0 (T M) := ⟨ht.1.trans hw.1, hw.2.le⟩
  have hle := endTiltI_antitone P hφ u θ (lower_subset_open M ht')
    (lower_subset_open M hw') hw.1.le
  exact (KLower_trial_le_tilt P hφ hu hw' hwθ).trans (hle.trans_eq heq)

theorem KLower_trial_continuous (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    ContinuousOn (fun t => priceI M.C_circ (KLower P) (trialPoint φ u t)) (Ioc 0 (T M)) := by
  have hh : Continuous (trialHeight φ u) := by unfold trialHeight; fun_prop
  have hk := KLower_continuousOn P (p := trialPoint φ u) (s := Ioc 0 (T M))
    continuousOn_const continuousOn_id hh.continuousOn
    (fun _ ht => lower_trial_closed hφ hu ht) (fun _ ht => ht.2)
  have hn : ContinuousOn (fun t => t - P_pi2 + KLower P (trialPoint φ u t) +
      M.C_circ * cos t * sin φ) (Ioc 0 (T M)) := by fun_prop
  exact hn.div continuous_sin.continuousOn fun _ ht =>
    (sin_pos_of_pos_of_lt_pi ht.1 (lower_subset_open M ht).2).ne'

theorem KLower_trial_antitone (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    AntitoneOn (fun t => priceI M.C_circ (KLower P) (trialPoint φ u t)) (Ioc 0 (T M)) := by
  intro x hx y hy hxy
  have hc := (KLower_trial_continuous P hφ hu).mono (Icc_subset_Ioc hx.1 hy.2)
  refine antitoneOn_of_upperRight hc ?_ (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  intro t ht
  have ht' : t ∈ Ioo 0 (T M) := ⟨hx.1.trans_le ht.1, ht.2.trans_le hy.2⟩
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [KLower_trial_eventually_le P hφ hu ht', self_mem_nhdsWithin] with w hw htw
  rw [EReal.coe_nonpos, slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (sub_nonneg.mpr (le_of_lt htw))

end

end DelaunayDirect.MediumAngles
