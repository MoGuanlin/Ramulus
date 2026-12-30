import DelaunayDirect.MediumAngles.TrialSupport
import DelaunayDirect.MediumAngles.MovingJoin

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

def tiltRight (M : MatchingRootBounds) (r t : ℝ) : Set ℝ :=
  {w | t ≤ w ∧ r + sin w ∈ trialX M w}

theorem trialX_tilt_eventually {M : MatchingRootBounds} {t r : ℝ}
    (ht : t ∈ Icc (T M) (π - b M)) (hx : r + sin t ∈ trialX M t)
    (hu : r + sin t = F M + M.a0 → P_pi2 ≤ t)
    (hl : r + sin t = T M + sin (b M) → t < P_pi2) :
    ∀ᶠ w in 𝓝[>] t, r + sin w ∈ trialX M w := by
  have hc : ContinuousAt (fun w => r + sin w) t := continuousAt_const.add continuous_sin.continuousAt
  rcases lt_or_ge t P_pi2 with hp | hp
  · have htop := hx.2.lt_of_ne (fun he => hp.not_ge (hu he))
    have hnear := mem_nhdsWithin_of_mem_nhds (t := Ioi t)
      (hc.preimage_mem_nhds (Iio_mem_nhds htop))
    rcases lt_or_ge t (b M) with hb | hb
    · rw [trialX, min_eq_left hb.le] at hx
      filter_upwards [Ioo_mem_nhdsGT hb, hnear] with w hw hw'
      rw [trialX, min_eq_left hw.2.le]
      exact ⟨add_le_add_left (le_of_add_le_add_right hx.1) _, le_of_lt hw'⟩
    rw [trialX, min_eq_right hb] at hx
    filter_upwards [Ioo_mem_nhdsGT hp, hnear] with w hw hw'
    rw [trialX, min_eq_right (hb.trans hw.1.le)]
    have hs := sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans ((b_pos M).le.trans hb)) hw.2.le hw.1.le
    exact ⟨hx.1.trans (add_le_add_right hs _), le_of_lt hw'⟩
  have hb := (b_lt_P M).le.trans hp
  rw [trialX, min_eq_right hb] at hx
  have hbot := hx.1.lt_of_ne (fun he => hp.not_gt (hl he.symm))
  have hπ := ht.2.trans_lt (sub_lt_self _ (b_pos M))
  filter_upwards [Ioo_mem_nhdsGT hπ,
    mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (Ioi_mem_nhds hbot))] with w hw hw'
  rw [trialX, min_eq_right (hb.trans hw.1.le)]
  have hs : sin w ≤ sin t := by
    rw [← cos_sub_pi_div_two, ← cos_sub_pi_div_two t]
    exact cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hp)
      ((sub_le_self _ pi_div_two_pos.le).trans hw.2.le) (sub_le_sub_right hw.1.le _)
  exact ⟨le_of_lt hw', (add_le_add_right hs _).trans hx.2⟩

namespace CrossingSigns

variable {M : MatchingRootBounds} (P : ProfileBounds M) (H : CrossingSigns M)
  {r t w y : ℝ}
include H

theorem clippedX_mem_trialX (ht : T M ≤ t) (hy : y ∈ Icc (T M) (F M)) :
    clippedX M t y ∈ trialX M t := by
  rw [trialX, ← H.clippedX_image ht]
  exact mem_image_of_mem _ hy

theorem trialCandidate_raw (φ u : ℝ) (hr : r ∈ Icc (T M) (F M)) (ht : t ∈ Icc (T M) (d M r)) :
    trialCandidate P φ u t (r + sin t) = tiltI M.C_circ φ u (φ - r) t (k P r t) := by
  have hk := H.kt_clippedX P ht.1 hr
  rw [clippedX, dStar, min_eq_left ht.2] at hk
  rw [trialCandidate_tilt, hk]

theorem trialCandidate_raw_deriv (φ u : ℝ) (hr : r ∈ Icc (T M) (F M))
    (ht : t ∈ Icc (T M) (d M r)) :
    HasDerivWithinAt (fun w => trialCandidate P φ u w (r + sin w))
      (-rawLoss M.C_circ φ r / sin t ^ 2) (Icc (T M) (d M r)) t := by
  have hs := trial_sin_pos ⟨ht.1, ht.2.trans ((H.d_mem hr).2.trans (b_le_supplement M))⟩
  exact (tiltI_raw_hasDerivAt P φ u r hs.ne').hasDerivWithinAt.congr_of_mem
    (fun _ => H.trialCandidate_raw P φ u hr) ht

theorem kt_tilt_frozen (hy : y ∈ Icc (T M) (F M)) (hd : d M y ≤ t)
    (he : r + sin t = frozenX M y) (hw : w ∈ tiltRight M r t) :
    r + sin w ∈ Icc (frozenX M (T M)) (frozenX M (F M)) ∧
      kt P w (r + sin w) = kFrozen P (r + sin w) := by
  obtain ⟨htw, hx⟩ := hw
  have hF : frozenX M (F M) = F M + M.a0 := by rw [frozenX, H.d_fixed H.r₁_mem.2.le, sin_T]
  rcases le_or_gt (b M) w with hb | hb
  · rw [frozenX, H.d_T, hF]
    rw [trialX, min_eq_right hb] at hx
    exact ⟨hx, ite_eq_right (fun h => hb.not_gt h.1)⟩
  have ht := (H.d_mem hy).1.trans hd
  have hs := (middleX_left_strictMono M).monotoneOn ⟨ht, htw.trans hb.le⟩
    ⟨ht.trans htw, hb.le⟩ htw
  have hxy : frozenX M y ≤ r + sin w := by
    rw [← he]
    exact add_le_add_right (le_of_add_le_add_left hs) _
  have hl := H.frozenX_strictMono.monotoneOn (left_mem_Icc.mpr (T_lt_F M).le) hy hy.1
  refine ⟨⟨hl.trans hxy, hx.2.trans_eq hF.symm⟩,
    H.kt_frozen_of_le P (H.d_mem hy) (hd.trans htw) (le_trans ?_ hxy)⟩
  have hm := H.free_subset (show min y (r₁ M) ∈ Icc (T M) (r₁ M) from
    ⟨le_min hy.1 H.r₁_mem.1.le, min_le_right ..⟩)
  rw [transition, frozenX, d, crossing_beta M hm]
  exact add_le_add_left (min_le_left ..) _

theorem trialCandidate_frozen_deriv (φ u : ℝ) (hy : y ∈ Icc (T M) (F M)) (hd : d M y ≤ t)
    (he : r + sin t = frozenX M y) (hs : sin t ≠ 0) :
    HasDerivWithinAt (fun w => trialCandidate P φ u w (r + sin w))
      (-(rawLoss M.C_circ φ r + frozenS P (frozenX M y) t) / sin t ^ 2) (tiltRight M r t) t := by
  have ht : t ∈ tiltRight M r t := by
    have hx := H.clippedX_mem_trialX ((H.d_mem hy).1.trans hd) hy
    rw [clippedX, dStar, min_eq_right hd] at hx
    exact ⟨le_rfl, he.symm ▸ hx⟩
  have hk := H.tiltI_frozen_hasDerivWithinAt P φ u ht hs (r := r)
    (fun _ hw => (H.kt_tilt_frozen P hy hd he hw).1)
  rw [he] at hk
  refine hk.congr_of_mem ?_ ht
  intro v hv
  rw [trialCandidate_tilt, (H.kt_tilt_frozen P hy hd he hv).2]

theorem tilt_partials_transition (ht : t ∈ Icc (T M) (b M)) :
    let x := transition M t
    let m := derivWithin (fun w => kt P w x) (Ici (T M)) t +
      derivWithin (kt P t) (trialX M t) x * cos t
    kT P (crossing M t) t = m ∧ frozenSlope P x * cos t = m := by
  have hc := H.crossing_mem ht
  have hx := H.clippedX_mem_trialX ht.1 hc
  rw [H.clippedX_transition ht, trialX, min_eq_left ht.2] at hx
  have hlt := H.frozenX_lt
  rw [frozenX, H.d_T, frozenX, H.d_fixed H.r₁_mem.2.le, sin_T] at hlt
  have hi := ((middleX_left_strictMono M).monotoneOn ht
    (right_mem_Icc.mpr H.T_lt_b.le) ht.2).trans_lt hlt
  have hs := H.frozenSlope_eq P hc
  rw [frozenX, H.d_crossing ht, midSlope_profile P (H.free_mem_profile P (H.crossing_spec ht).1).2]
    at hs
  have hk := H.kT_free P (H.crossing_spec ht).1
  rw [H.d_crossing ht] at hk
  dsimp only
  rw [trialX, min_eq_left ht.2,
    (H.kt_derivative_t_transition P ht).derivWithin (uniqueDiffOn_Ici _ t ht.1),
    (H.kt_derivative_x_transition P ht).derivWithin (uniqueDiffOn_Icc hi _ hx),
    zero_add, transition, hs, hk, mul_comm (cos t)]
  exact ⟨rfl, rfl⟩

theorem frozenS_transition (ht : t ∈ Icc (T M) (b M)) : frozenS P (transition M t) t = 0 := by
  obtain ⟨hr, hf⟩ := H.tilt_partials_transition P ht
  rw [frozenS, frozenSExpr, H.kFrozen_transition P ht, mul_comm (frozenSlope P _) (sin t),
    mul_assoc (sin t), hf.trans hr.symm, transition, add_sub_cancel_right, raw_cancel]

theorem trialCandidate_transition_deriv (φ u : ℝ) (ht : t ∈ Icc (T M) (b M)) :
    HasDerivWithinAt (fun w => trialCandidate P φ u w (crossing M t + sin w))
      (-rawLoss M.C_circ φ (crossing M t) / sin t ^ 2)
      {w | T M ≤ w ∧ crossing M t + sin w ∈ trialX M w} t := by
  have hc := H.crossing_mem ht
  have hd := H.d_crossing ht
  have hs := trial_sin_pos ⟨ht.1, ht.2.trans (b_le_supplement M)⟩
  have hr := H.trialCandidate_raw_deriv P φ u hc ⟨ht.1, hd.ge⟩
  have he : crossing M t + sin t = frozenX M (crossing M t) := by rw [frozenX, hd]
  have hf := H.trialCandidate_frozen_deriv P φ u hc hd.le he hs.ne'
  rw [hd] at hr
  rw [← he, show crossing M t + sin t = transition M t from rfl, H.frozenS_transition P ht,
    add_zero] at hf
  refine (hr.union hf).mono ?_
  rintro v ⟨hv, hx⟩
  exact (le_total v t).imp (fun h => ⟨hv, h⟩) (fun h => ⟨h, hx⟩)

theorem trialCandidate_tilt_right (φ u : ℝ) (ht : t ∈ Icc (T M) (π - b M))
    (hy : y ∈ Icc (T M) (F M)) (he : r + sin t = clippedX M t y)
    (ha : ∀ᶠ w in 𝓝[>] t, r + sin w ∈ trialX M w) :
    HasDerivWithinAt (fun w => trialCandidate P φ u w (r + sin w))
      (-(rawLoss M.C_circ φ r + if t < d M y then 0 else frozenS P (frozenX M y) t) /
        sin t ^ 2) (Ioi t) t := by
  rw [clippedX, dStar] at he
  split_ifs with hd
  · rw [min_eq_left hd.le, add_left_inj] at he
    subst r
    rw [add_zero]
    refine (H.trialCandidate_raw_deriv P φ u hy ⟨ht.1, hd.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with w hw
    exact ⟨ht.1.trans hw.1.le, hw.2.le⟩
  rw [min_eq_right (le_of_not_gt hd)] at he
  refine (H.trialCandidate_frozen_deriv P φ u hy (le_of_not_gt hd) he
    (trial_sin_pos ht).ne').mono_of_mem_nhdsWithin ?_
  filter_upwards [ha, self_mem_nhdsWithin] with w hw htw
  exact ⟨le_of_lt htw, hw⟩

theorem trialCandidate_scaled_deriv (φ u : ℝ) (ht : t ∈ Icc (T M) (π - b M))
    (hy : y ∈ Icc (T M) (F M)) (he : r + sin t = clippedX M t y)
    (ha : ∀ᶠ w in 𝓝[>] t, r + sin w ∈ trialX M w) :
    -(sin t ^ 2) * derivWithin (fun w => trialCandidate P φ u w (r + sin w)) (Ioi t) t =
      rawLoss M.C_circ φ r + if t < d M y then 0 else frozenS P (frozenX M y) t := by
  rw [(H.trialCandidate_tilt_right P φ u ht hy he ha).derivWithin (uniqueDiffWithinAt_Ioi t),
    neg_div, neg_mul_neg, mul_div_cancel₀ _ (pow_ne_zero _ (trial_sin_pos ht).ne')]

theorem WTrial_tilt_limsup (φ u : ℝ) (ht : t ∈ Icc (T M) (π - b M))
    (hy : y ∈ Icc (T M) (F M)) (he : r + sin t = clippedX M t y)
    (hm : trialCandidate P φ u t (r + sin t) = WTrial P φ u t)
    (ha : ∀ᶠ w in 𝓝[>] t, r + sin w ∈ trialX M w) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) ≤
      (-(rawLoss M.C_circ φ r + if t < d M y then 0 else frozenS P (frozenX M y) t) /
        sin t ^ 2 : ℝ) :=
  H.WTrial_limsup_le P φ u ht.1 (trial_sin_pos ht) (X := fun w => r + sin w) hm ha
    (H.trialCandidate_tilt_right P φ u ht hy he ha)

end CrossingSigns

end

end DelaunayDirect.MediumAngles
