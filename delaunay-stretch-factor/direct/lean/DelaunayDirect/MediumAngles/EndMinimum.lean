import DelaunayDirect.MediumAngles.FixedXSign

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {t u x : ℝ}

def untiltedK (C r z t w : ℝ) : ℝ :=
  P_pi2 - t - z * sin t - C * sin (r - t) + 2 * sin t * w

theorem untiltedK_saturation (r t : ℝ) :
    untiltedK M.C_circ r 1 t (G P r) = k P r t := by
  rw [untiltedK, G, k, sin_sub, sin_add]
  ring

theorem cot_antitone : AntitoneOn cot (Ioo 0 π) := by
  intro x hx y hy hxy
  have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hxy)
    ((sub_le_self y hx.1.le).trans hy.2.le)
  rw [sin_sub, sub_nonneg, mul_comm (sin y)] at hs
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_le_div_iff₀
    (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  exact hs

theorem B_continuous : Continuous (B P) := by
  have hl : ContinuousOn (B P) (Iic (T M)) :=
    fun _ hr => (B_cos_hasDerivWithinAt P hr).continuousWithinAt
  have hu : ContinuousOn (B P) (Ici (F M)) :=
    fun _ hr => (B_zero_hasDerivWithinAt P hr).continuousWithinAt
  have hm := hl.union_of_isClosed (B_continuous_mid P) isClosed_Iic isClosed_Icc
  rw [Iic_union_Icc_eq_Iic (T_lt_F M).le] at hm
  rw [← continuousOn_univ, ← Iic_union_Ici (a := F M)]
  exact hm.union_of_isClosed hu isClosed_Iic isClosed_Ici

theorem KEnd_isLeast (φ h : ℝ) (ht : t ≤ P_pi2) :
    IsLeast ((fun y => k P y t - M.C_circ * h * sin (φ - y)) '' Icc t (π - t))
      (KEnd P φ t h) := by
  have hne : t ≤ π - t := by unfold P_pi2 at ht; linarith
  have hc : Continuous (fun y => k P y t - M.C_circ * h * sin (φ - y)) := by
    have hB := B_continuous P
    unfold k
    fun_prop
  obtain ⟨y, hy, he, hm⟩ := isCompact_Icc.exists_sInf_image_eq_and_le
    (nonempty_Icc.mpr hne) hc.continuousOn
  refine ⟨⟨y, hy, he.symm⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact he.trans_le (hm z hz)

theorem endX_nested (ht : t ∈ Ioc 0 (T M)) (hu : u ∈ Ioc 0 (T M)) (htu : t ≤ u)
    (hx : x - sin u ∈ Icc u (π - u)) : x - sin t ∈ Icc t (π - t) := by
  rcases htu.eq_or_lt with rfl | h
  · exact hx
  have hπ := ((end_acute hu).2.trans (half_lt_self pi_pos)).le
  obtain ⟨hl, hr⟩ := abs_lt.mp (positivePath_guard x ht.1.le hπ h)
  constructor <;> linarith [hx.1, hx.2]

theorem k_fixedX_end_right (ht : t ∈ Ioc 0 (T M)) (hx : x - sin t ∈ Icc t (π - t)) :
    ∃ v, 0 ≤ v ∧ HasDerivWithinAt (fun u => k P (x - sin u) u) v (Ici t) t := by
  have ha := end_acute ht
  have hc : ContinuousAt (fun u => x - sin u) t := continuousAt_const.sub continuous_sin.continuousAt
  have hm : ∀ᶠ u in 𝓝[≥] t, x - sin u ≤ x - sin t := by
    filter_upwards [Icc_mem_nhdsGE ha.2] with u hu
    exact sub_le_sub_left (sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans ha.1.le) hu.2 hu.1) x
  have he := D₀_nonneg_end P ht hx
  rcases le_or_gt (x - sin t) (T M) with hT | hT
  · refine ⟨_, he.1 hT, (k_fixedX_hasDerivWithinAt P
      (B_cos_hasDerivWithinAt P hT)).mono_of_mem_nhdsWithin ?_⟩
    exact hm.mono fun _ h => h.trans hT
  rcases le_or_gt (x - sin t) (F M) with hF | hF
  · have hr := mem_Icc.mpr ⟨hT.le, hF⟩
    refine ⟨_, D₀_nonneg_mid P ht hr, (k_fixedX_hasDerivWithinAt P
      (B_mid_hasDerivWithinAt P hr)).mono_of_mem_nhdsWithin ?_⟩
    filter_upwards [hm, mem_nhdsWithin_of_mem_nhds
      (hc.preimage_mem_nhds (Ici_mem_nhds hT))] with u hu hu'
    exact ⟨hu', hu.trans hF⟩
  exact ⟨_, he.2.2.2 hF.le, (k_fixedX_hasDerivWithinAt P
    (B_zero_hasDerivWithinAt P hF.le)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (Ici_mem_nhds hF)))⟩

theorem k_fixedX_mono_end (ht : t ∈ Ioc 0 (T M)) (hu : u ∈ Ioc 0 (T M))
    (hx : x - sin u ∈ Icc u (π - u)) :
    MonotoneOn (fun v => k P (x - sin v) v) (Icc t u) := by
  apply monotoneOn_of_rightSlopes
  · have hB := B_continuous P
    unfold k
    fun_prop
  intro v hv ε hε
  have hv' : v ∈ Ioc 0 (T M) := ⟨ht.1.trans_le hv.1, hv.2.le.trans hu.2⟩
  obtain ⟨d, hd, hder⟩ := k_fixedX_end_right P hv' (endX_nested hv' hu hv.2.le hx)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl v)).mp
    (hasDerivWithinAt_Ioi_iff_Ici.mpr hder)
  exact hs.eventually_const_lt ((neg_lt_zero.mpr hε).trans_le hd)

theorem KEnd_mono (γ h : ℝ) :
    MonotoneOn (fun f => KEnd P (γ - sin f) f h) (Ioc 0 (T M)) := by
  intro t ht u hu htu
  obtain ⟨y, hy, he⟩ := (KEnd_isLeast P (γ - sin u) h (end_acute hu).2.le).1
  have hx : y + sin u - sin u ∈ Icc u (π - u) := by rwa [add_sub_cancel_right]
  have hk := k_fixedX_mono_end P ht hu hx (left_mem_Icc.mpr htu) (right_mem_Icc.mpr htu) htu
  have hl := (KEnd_isLeast P (γ - sin t) h (end_acute ht).2.le).2
    (mem_image_of_mem _ (endX_nested ht hu htu hx))
  refine hl.trans (le_trans ?_ he.le)
  dsimp only at hk ⊢
  rw [sub_sub_sub_cancel_right, sub_sub γ (sin u) y, add_comm (sin u) y]
  rw [add_sub_cancel_right] at hk
  exact sub_le_sub_right hk _

theorem exitMinimum_mono (γ H : ℝ) :
    MonotoneOn (fun f => sInf ((fun y => k P y f + M.C_circ * H * sin (γ - sin f - y))
      '' Icc f (π - f))) (Ioc 0 (T M)) := by
  simpa only [KEnd, mul_neg, neg_mul, sub_neg_eq_add] using KEnd_mono P γ (-H)

end

end DelaunayDirect.MediumAngles
