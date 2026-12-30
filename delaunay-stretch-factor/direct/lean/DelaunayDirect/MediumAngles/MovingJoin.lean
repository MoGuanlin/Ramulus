import DelaunayDirect.MediumAngles.FrozenDerivative

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r t u x : ℝ}

theorem k_fixedT_hasDerivWithinAt_x (hr : r ∈ Icc (T M) (F M)) (t : ℝ) :
    HasDerivWithinAt (fun x => k P (x - sin t) t) (kR M r t (midSlope P r))
      (Icc (T M + sin t) (F M + sin t)) (r + sin t) := by
  have hd := k_hasDerivWithinAt_r P (B_mid_hasDerivWithinAt P hr) t
  have hm : MapsTo (fun x => x - sin t) (Icc (T M + sin t) (F M + sin t)) (Icc (T M) (F M)) :=
    fun _ hx => ⟨le_sub_iff_add_le.mpr hx.1, sub_le_iff_le_add.mpr hx.2⟩
  have hx := (hasDerivWithinAt_id (r + sin t) (Icc (T M + sin t) (F M + sin t))).sub_const (sin t)
  exact (hd.comp_of_eq _ hx hm (add_sub_cancel_right r (sin t)).symm).congr_deriv (mul_one _)

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem clippedX_transition (ht : t ∈ Icc (T M) (b M)) :
    clippedX M t (crossing M t) = transition M t := by
  rw [clippedX, H.dStar_frozen ht le_rfl, H.d_crossing ht, transition]

theorem kt_transition (ht : t ∈ Icc (T M) (b M)) :
    kt P t (transition M t) = k P (crossing M t) t := by
  rw [← H.clippedX_transition ht, H.kt_clippedX P ht.1 (H.crossing_mem ht),
    H.dStar_frozen ht le_rfl, H.d_crossing ht]

theorem kt_eq_raw (ht : t ∈ Icc (T M) (b M)) (hx : x ∈ Icc (T M + sin t) (transition M t)) :
    kt P t x = k P (x - sin t) t := by
  have hr : x - sin t ∈ Icc (T M) (crossing M t) :=
    ⟨le_sub_iff_add_le.mpr hx.1, sub_le_iff_le_add.mpr hx.2⟩
  have he := H.kt_clippedX P ht.1 (Icc_subset_Icc_right (H.crossing_mem ht).2 hr)
  rwa [clippedX, H.dStar_raw ht hr, sub_add_cancel] at he

theorem kt_frozen_of_le (ht : t ∈ Icc (T M) (b M)) (hu : t ≤ u) (hx : transition M t ≤ x) :
    kt P u x = kFrozen P x := by
  unfold kt
  split_ifs with h
  · have hu' : u ∈ Icc (T M) (b M) := ⟨ht.1.trans hu, h.1.le⟩
    have he := h.2.antisymm ((H.transition_strictAnti.antitoneOn ht hu' hu).trans hx)
    rw [he, H.kFrozen_transition P hu', transition, add_sub_cancel_right]
  rfl

theorem kt_derivative_t_transition (ht : t ∈ Icc (T M) (b M)) :
    HasDerivWithinAt (fun u => kt P u (transition M t)) 0 (Ici (T M)) t := by
  rw [← Icc_union_Ici_eq_Ici ht.1]
  refine HasDerivWithinAt.union ?_ ?_
  · refine ((H.k_fixedX_transition P ht).mono Icc_subset_Iic_self).congr_of_mem ?_
      (right_mem_Icc.mpr ht.1)
    intro u hu
    rcases hu.2.eq_or_lt with rfl | h
    · rw [H.kt_transition P ht, transition, add_sub_cancel_right]
    have hu' : u ∈ Icc (T M) (b M) := ⟨hu.1, h.le.trans ht.2⟩
    exact ite_eq_left ⟨h.trans_le ht.2, (H.transition_strictAnti hu' ht h).le⟩
  exact (hasDerivWithinAt_const t _ (kFrozen P (transition M t))).congr_of_mem
    (fun _ hu => H.kt_frozen_of_le P ht hu le_rfl) self_mem_Ici

private theorem kt_derivative_x_raw (ht : t ∈ Icc (T M) (b M))
    (hr : r ∈ Icc (T M) (crossing M t)) :
    HasDerivWithinAt (kt P t) (kR M r (dStar M t r) (midSlope P r))
      (Icc (clippedX M t (T M)) (clippedX M t (crossing M t))) (clippedX M t r) := by
  have hc := H.crossing_mem ht
  have hd := k_fixedT_hasDerivWithinAt_x P (Icc_subset_Icc_right hc.2 hr) t
  rw [H.clippedX_transition ht, clippedX, H.dStar_raw ht (left_mem_Icc.mpr hc.1),
    clippedX, H.dStar_raw ht hr]
  exact (hd.mono (Icc_subset_Icc_right (add_le_add_left hc.2 (sin t)))).congr_of_mem
    (fun _ => H.kt_eq_raw P ht) ⟨add_le_add_left hr.1 _, add_le_add_left hr.2 _⟩

private theorem kt_derivative_x_frozen (ht : t ∈ Icc (T M) (b M))
    (hr : r ∈ Icc (crossing M t) (F M)) :
    HasDerivWithinAt (kt P t) (kR M r (dStar M t r) (midSlope P r))
      (Icc (clippedX M t (crossing M t)) (clippedX M t (F M))) (clippedX M t r) := by
  have hc := H.crossing_mem ht
  have hm := H.frozenX_strictMono.monotoneOn
  have hl := hm (left_mem_Icc.mpr (T_lt_F M).le) hc hc.1
  have hr' := Icc_subset_Icc_left hc.1 hr
  have he (y) (hy : crossing M t ≤ y) : clippedX M t y = frozenX M y := by
    rw [clippedX, H.dStar_frozen ht hy, frozenX]
  rw [he _ le_rfl, he _ hc.2, he _ hr.1, H.dStar_frozen ht hr.1]
  refine ((H.kFrozen_hasDerivWithinAt P hr').mono (Icc_subset_Icc_left hl)).congr_of_mem ?_
    ⟨hm hc hr' hr.1, hm hr' (right_mem_Icc.mpr (T_lt_F M).le) hr.2⟩
  intro y hy
  apply H.kt_frozen_of_le P ht le_rfl
  rw [← H.clippedX_transition ht, he _ le_rfl]
  exact hy.1

theorem kt_hasDerivWithinAt_x (ht : T M ≤ t) (hr : r ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (kt P t) (kR M r (dStar M t r) (midSlope P r))
      (Icc (T M + sin (min t (b M))) (F M + M.a0)) (clippedX M t r) := by
  have hc : ContinuousOn (clippedX M t) (Icc (T M) (F M)) :=
    continuousOn_id.add (continuous_sin.comp_continuousOn (continuousOn_const.inf H.d_continuous))
  have hm := H.clippedX_strictMono ht
  rw [← H.clippedX_image ht, hc.image_Icc_of_monotoneOn (T_lt_F M).le hm.monotoneOn]
  rcases le_total t (b M) with hb | hb
  · have ht' : t ∈ Icc (T M) (b M) := ⟨ht, hb⟩
    exact hasDerivWithinAt_param_join hm (H.crossing_mem ht') hr
      (H.kt_derivative_x_raw P ht') (H.kt_derivative_x_frozen P ht')
  have h := (T_lt_F M).le
  have hk : kt P t = kFrozen P := by ext x; simp [kt, hb.not_gt]
  simpa only [hk, clippedX, frozenX,
    H.dStar_central hb (left_mem_Icc.mpr h), H.dStar_central hb (right_mem_Icc.mpr h),
    H.dStar_central hb hr] using H.kFrozen_hasDerivWithinAt P hr

theorem kt_derivative_x_transition (ht : t ∈ Icc (T M) (b M)) :
    HasDerivWithinAt (kt P t) (kR M (crossing M t) t (deriv P.V_ext (crossing M t)))
      (Icc (T M + sin t) (F M + M.a0)) (transition M t) := by
  have hr := H.free_mem_profile P (H.crossing_spec ht).1
  simpa only [H.clippedX_transition ht, min_eq_left ht.2, H.dStar_frozen ht le_rfl,
    H.d_crossing ht, midSlope_profile P hr.2] using H.kt_hasDerivWithinAt_x P ht.1 (H.crossing_mem ht)

theorem kFrozen_derivative_x₀ :
    HasDerivWithinAt (kFrozen P) (kR M (T M) (b M) (deriv P.V_ext (T M)))
      (Ici (T M + sin (b M))) (T M + sin (b M)) := by
  have hl := left_mem_Icc.mpr (T_lt_F M).le
  simpa only [frozenX, H.d_T, midSlope_profile P (R_mem P).1.le] using
    (H.kFrozen_hasDerivWithinAt P hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE H.frozenX_lt)

theorem kFrozen_x₀ : kFrozen P (x₀ M) = k₀ M := by
  have he := H.kFrozen_eq P (left_mem_Icc.mpr (T_lt_F M).le)
  have hv : P.V_ext (T M) = M.C_circ * cos (T M) - 1 := P.hV_ext_reg.1
  rw [frozenX, H.d_T, k, B_profile P (left_mem_Icc.mpr (R_mem P).1.le), hv] at he
  exact he

theorem kFrozen_derivative_x₀_eval :
    HasDerivWithinAt (kFrozen P) (k₀Slope M) (Ici (x₀ M)) (x₀ M) := by
  have hi := profile_mem_interior P (left_mem_Icc.mpr (R_mem P).1.le)
  have hv : P.V_ext (T M) = M.C_circ * cos (T M) - 1 := P.hV_ext_reg.1
  refine (H.kFrozen_derivative_x₀ P).congr_deriv ?_
  rw [(V_ext_hasDerivAt P hi).deriv, odeRHS_eq_beta P (T_mem_domR M), hv]
  rfl

theorem k₀_neg (E : EndpointSigns M) : kFrozen P (T M + sin (b M)) < 0 :=
  (H.kFrozen_x₀ P).trans_lt E.value

theorem k₀_slope_pos (E : EndpointSigns M) :
    0 < derivWithin (kFrozen P) (Ici (T M + sin (b M))) (T M + sin (b M)) := by
  rw [← x₀, (H.kFrozen_derivative_x₀_eval P).derivWithin (uniqueDiffWithinAt_Ici _)]
  exact E.slope

end CrossingSigns

end

end DelaunayDirect.MediumAngles
