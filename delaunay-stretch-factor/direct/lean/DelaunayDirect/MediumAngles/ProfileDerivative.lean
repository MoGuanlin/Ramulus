import DelaunayDirect.MediumAngles.MiddleMinimum

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r t x p : ℝ}

def kT (r t : ℝ) : ℝ :=
  -1 + cos t - M.C_circ * cos (r + t) + 2 * cos t * B P r

def D₀ (M : MatchingRootBounds) (r t v p : ℝ) : ℝ :=
  2 * cos t * (v - sin t * p) - (1 - cos t) * (1 + M.C_circ * cos (r + t))

theorem kT_sub_cos_mul_kR (r t p : ℝ) :
    kT P r t - cos t * kR M r t p = D₀ M r t (B P r) p := by
  unfold kT kR D₀
  ring

theorem k_hasDerivWithinAt {f g : ℝ → ℝ} {u f' g' : ℝ} {S J : Set ℝ}
    (hf : HasDerivWithinAt f f' S u) (hg : HasDerivWithinAt g g' S u)
    (hB : HasDerivWithinAt (B P) p J (f u)) (hm : MapsTo f S J) :
    HasDerivWithinAt (fun y => k P (f y) (g y))
      (kR M (f u) (g u) p * f' + kT P (f u) (g u) * g') S u := by
  have h₁ := ((hg.const_sub P_pi2).fun_add hg.sin).fun_sub
    ((hf.fun_add hg).sin.const_mul M.C_circ)
  have h₂ := (hg.sin.const_mul 2).fun_mul (hB.comp u hf hm)
  refine (h₁.fun_add h₂).congr_deriv ?_
  simp only [Function.comp_apply, kR, kT]
  ring

theorem k_hasDerivWithinAt_r {J : Set ℝ} (hB : HasDerivWithinAt (B P) p J r) (t : ℝ) :
    HasDerivWithinAt (fun y => k P y t) (kR M r t p) J r := by
  simpa using k_hasDerivWithinAt P (hasDerivWithinAt_id r J)
    (hasDerivWithinAt_const r J t) hB (mapsTo_id J)

theorem k_hasDerivAt_t (r t : ℝ) : HasDerivAt (k P r) (kT P r t) t := by
  have hi := hasDerivAt_id' t
  have h₁ := ((hi.const_sub P_pi2).fun_add hi.sin).fun_sub
    ((hi.const_add r).sin.const_mul M.C_circ)
  exact (h₁.fun_add ((hi.sin.const_mul 2).mul_const (B P r))).congr_deriv (by unfold kT; ring)

theorem k_fixedX_hasDerivWithinAt {J : Set ℝ}
    (hB : HasDerivWithinAt (B P) p J (x - sin t)) :
    HasDerivWithinAt (fun u => k P (x - sin u) u)
      (D₀ M (x - sin t) t (B P (x - sin t)) p) ((fun u => x - sin u) ⁻¹' J) t := by
  have hi := hasDerivWithinAt_id t ((fun u => x - sin u) ⁻¹' J)
  refine (k_hasDerivWithinAt P (hi.sin.const_sub x) hi hB (mapsTo_preimage _ _)).congr_deriv ?_
  rw [← kT_sub_cos_mul_kR, id_eq]
  ring

theorem odeRHS_eq_of_min {c r v j : ℝ} (hj : j ∈ Ioo 0 P_pi2)
    (hm : ∀ t ∈ Ioo 0 P_pi2, odeObj c r v j ≤ odeObj c r v t) :
    odeRHS c r v = odeObj c r v j := by
  apply IsLeast.csInf_eq
  refine ⟨⟨j, hj, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hm t ht

theorem odeRHS_eq_beta (hr : r ∈ domR) :
    odeRHS M.C_circ r (P.V_ext r) = odeObj M.C_circ r (P.V_ext r) (beta M r) := by
  rw [P.hV_ext_agree r hr]
  exact odeRHS_eq_of_min (M.hbeta_mem _ M.hmatch.1.1 r hr) (M.hbeta_min _ M.hmatch.1.1 r hr)

theorem odeRHS_eq_beta_ext (hr : r ∈ domExt M.a0) :
    odeRHS M.C_circ r (P.V_ext r) = odeObj M.C_circ r (P.V_ext r) (P.beta_ext r) :=
  odeRHS_eq_of_min (P.hbeta_ext_mem r hr) (P.hbeta_ext_min r hr)

def profileInterior : Set ℝ := Ioo (82 / 100) (204 / 100)

theorem profile_mem_interior (hr : r ∈ Icc (T M) P.R_zero) : r ∈ profileInterior :=
  ⟨lt_of_lt_of_le (by linarith [(T_bounds M).1]) hr.1,
    lt_of_le_of_lt hr.2 (by linarith [P.hR_bounds.2])⟩

theorem profile_mem_domExt (hr : r ∈ Icc (T M) P.R_zero) : r ∈ domExt M.a0 :=
  ⟨hr.1, (profile_mem_interior P hr).2.le⟩

theorem V_ext_hasDerivAt (hr : r ∈ profileInterior) :
    HasDerivAt P.V_ext (odeRHS M.C_circ r (P.V_ext r)) r := by
  rcases le_or_gt r (T M) with h | h
  · have hn : domR ∈ 𝓝 r := Icc_mem_nhds hr.1 (by linarith [(T_bounds M).2])
    have hm := mem_of_mem_nhds hn
    have hd := ((M.hV_reg _ M.hmatch.1.1).2 r hm).2
    rw [P.hV_ext_agree r hm]
    exact (hd.congr_of_mem P.hV_ext_agree hm).hasDerivAt hn
  have hn : domExt M.a0 ∈ 𝓝 r := Icc_mem_nhds h hr.2
  exact (P.hV_ext_reg.2 r (mem_of_mem_nhds hn)).2.hasDerivAt hn

theorem B_profile_hasDerivWithinAt (hr : r ∈ Icc (T M) P.R_zero) :
    HasDerivWithinAt (B P) (deriv P.V_ext r) (Icc (T M) P.R_zero) r := by
  have hd := (V_ext_hasDerivAt P (profile_mem_interior P hr)).differentiableAt.hasDerivAt
  exact hd.hasDerivWithinAt.congr_of_mem (fun _ => B_profile P) hr

private theorem tan_half_eq (ht : t ∈ Ioo 0 P_pi2) :
    tan (t / 2) = (1 - cos t) / sin t := by
  have hu : t < π / 2 := ht.2
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (hu.trans (half_lt_self pi_pos))
  have hc := cos_pos_of_mem_Ioo (x := t / 2) ⟨by linarith [ht.1, pi_pos], by linarith [ht.1]⟩
  rw [eq_div_iff hs.ne', tan_eq_sin_div_cos,
    show sin t = 2 * sin (t / 2) * cos (t / 2) by rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero],
    show cos t = 1 - 2 * sin (t / 2) ^ 2 by
      rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ _ two_ne_zero]]
  field_simp
  ring

def profileD₀ (r t : ℝ) : ℝ := D₀ M r t (P.V_ext r) (deriv P.V_ext r)

theorem profileD₀_eq_gap (hr : r ∈ profileInterior) (ht : t ∈ Ioo 0 P_pi2) :
    profileD₀ P r t = 2 * sin t * cos t *
      (odeObj M.C_circ r (P.V_ext r) t - odeRHS M.C_circ r (P.V_ext r)) := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (lt_trans ht.2 (half_lt_self pi_pos))
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ht.1, ht.2⟩
  rw [profileD₀, D₀, (V_ext_hasDerivAt P hr).deriv, odeObj, tan_half_eq ht]
  field_simp
  ring

theorem profileD₀_nonneg (hr : r ∈ profileInterior) (ht : t ∈ Ioo 0 P_pi2) :
    0 ≤ profileD₀ P r t := by
  rw [profileD₀_eq_gap P hr ht]
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (lt_trans ht.2 (half_lt_self pi_pos))
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ht.1, ht.2⟩
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  rcases le_total (T M) r with h | h
  · have he : r ∈ domExt M.a0 := ⟨h, hr.2.le⟩
    rw [odeRHS_eq_beta_ext P he]
    exact P.hbeta_ext_min r he t ht
  have hm : r ∈ domR := ⟨hr.1.le, by linarith [(T_bounds M).2]⟩
  rw [odeRHS_eq_beta P hm, P.hV_ext_agree r hm]
  exact M.hbeta_min _ M.hmatch.1.1 r hm t ht

theorem profileD₀_beta_ext (hr : r ∈ Icc (T M) P.R_zero) :
    profileD₀ P r (P.beta_ext r) = 0 := by
  have he := profile_mem_domExt P hr
  rw [profileD₀_eq_gap P (profile_mem_interior P hr) (P.hbeta_ext_mem r he),
    odeRHS_eq_beta_ext P he, sub_self, mul_zero]

theorem profileD₀_beta (hr : r ∈ domR) (hi : r ∈ profileInterior) :
    profileD₀ P r (beta M r) = 0 := by
  have hb : beta M r ∈ Ioo 0 P_pi2 := M.hbeta_mem _ M.hmatch.1.1 r hr
  rw [profileD₀_eq_gap P hi hb, odeRHS_eq_beta P hr, sub_self, mul_zero]

theorem D₀_nonneg_profile (hr : r ∈ Icc (T M) P.R_zero) (ht : t ∈ Ioo 0 P_pi2) :
    0 ≤ D₀ M r t (B P r) (deriv P.V_ext r) := by
  rw [B_profile P hr]
  exact profileD₀_nonneg P (profile_mem_interior P hr) ht

theorem k_fixedX_profile (hr : x - sin t ∈ Icc (T M) P.R_zero) :
    HasDerivWithinAt (fun u => k P (x - sin u) u) (profileD₀ P (x - sin t) t)
      ((fun u => x - sin u) ⁻¹' Icc (T M) P.R_zero) t := by
  simpa only [B_profile P hr, profileD₀] using
    k_fixedX_hasDerivWithinAt P (B_profile_hasDerivWithinAt P hr)

theorem k_fixedX_profile_interior (hr : x - sin t ∈ Ioo (T M) P.R_zero) :
    HasDerivAt (fun u => k P (x - sin u) u) (profileD₀ P (x - sin t) t) t :=
  (k_fixedX_profile P (Ioo_subset_Icc_self hr)).hasDerivAt
    ((continuousAt_const.sub continuous_sin.continuousAt).preimage_mem_nhds (Icc_mem_nhds hr.1 hr.2))

theorem fixedX_profile_mem_left (ht : t ∈ Ioo 0 P_pi2) (hr : x - sin t ∈ Ico (T M) P.R_zero) :
    ∀ᶠ u in 𝓝[≤] t, x - sin u ∈ Icc (T M) P.R_zero := by
  have hc : ContinuousAt (fun u => x - sin u) t := continuousAt_const.sub continuous_sin.continuousAt
  filter_upwards [Icc_mem_nhdsLE ht.1,
    mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (Iic_mem_nhds hr.2))] with u hu hu'
  have hs := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans hu.1) ht.2.le hu.2
  exact ⟨hr.1.trans (sub_le_sub_left hs x), hu'⟩

theorem k_fixedX_profile_left (ht : t ∈ Ioo 0 P_pi2) (hr : x - sin t ∈ Ico (T M) P.R_zero) :
    HasDerivWithinAt (fun u => k P (x - sin u) u) (profileD₀ P (x - sin t) t) (Iic t) t :=
  (k_fixedX_profile P (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
    (fixedX_profile_mem_left P ht hr)

theorem k_fixedX_profile_right (ht : t ∈ Ioo 0 P_pi2) (hr : x - sin t ∈ Ioc (T M) P.R_zero) :
    HasDerivWithinAt (fun u => k P (x - sin u) u) (profileD₀ P (x - sin t) t) (Ici t) t := by
  have hc : ContinuousAt (fun u => x - sin u) t := continuousAt_const.sub continuous_sin.continuousAt
  refine (k_fixedX_profile P (Ioc_subset_Icc_self hr)).mono_of_mem_nhdsWithin ?_
  filter_upwards [Icc_mem_nhdsGE ht.2,
    mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (Ici_mem_nhds hr.1))] with u hu hu'
  have hs := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans ht.1.le) hu.2 hu.1
  exact ⟨hu', (sub_le_sub_left hs x).trans hr.2⟩

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem free_mem_profile (hr : r ∈ Icc (T M) (r₁ M)) : r ∈ Icc (T M) P.R_zero :=
  ⟨hr.1, by linarith [hr.2, H.r₁_spec.1.2, P.hR_bounds.1]⟩

theorem profileD₀_free (hr : r ∈ Icc (T M) (r₁ M)) : profileD₀ P r (d M r) = 0 := by
  rw [d, min_eq_left hr.2]
  exact profileD₀_beta P (H.free_subset hr) (profile_mem_interior P (H.free_mem_profile P hr))

theorem profileD₀_crossing (ht : t ∈ Icc (T M) (b M)) :
    profileD₀ P (crossing M t) t = 0 := by
  simpa only [H.d_crossing ht] using H.profileD₀_free P (H.crossing_spec ht).1

theorem k_fixedX_transition (ht : t ∈ Icc (T M) (b M)) :
    HasDerivWithinAt (fun u => k P (transition M t - sin u) u) 0 (Iic t) t := by
  have hr := (H.crossing_spec ht).1
  have hm : transition M t - sin t ∈ Ico (T M) P.R_zero := by
    rw [transition, add_sub_cancel_right]
    exact ⟨hr.1, by linarith [hr.2, H.r₁_spec.1.2, P.hR_bounds.1]⟩
  have ha : t ∈ Ioo 0 P_pi2 :=
    ⟨lt_of_lt_of_le (by linarith [(T_bounds M).1]) ht.1, ht.2.trans_lt (b_lt_P M)⟩
  refine (k_fixedX_profile_left P ha hm).congr_deriv ?_
  rw [transition, add_sub_cancel_right, H.profileD₀_crossing P ht]

end CrossingSigns

end

end DelaunayDirect.MediumAngles
