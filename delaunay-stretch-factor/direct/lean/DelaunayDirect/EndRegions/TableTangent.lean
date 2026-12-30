import DelaunayDirect.EndRegions.TableSaturation

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set SignedTable

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r x t θ : ℝ}

def profileTangent (r x : ℝ) := P.V_ext r + deriv P.V_ext r * (x - r)

lemma tangent_le_regular (hr : r ∈ Icc (T M) P.R_zero) (hx : x ∈ Icc (T M) P.R_zero) :
    profileTangent P r x ≤ B P x := by
  have hv : ConvexOn ℝ (Icc (T M) P.R_zero) P.V_ext :=
    (B_convex_regular P).congr (fun _ hy => B_regular P hy)
  have hd := V_hasDerivAt P (mem_ext P hr)
  rw [profileTangent, B_regular P hx]
  rcases lt_trichotomy r x with h | rfl | h
  · have hs := hv.le_slope_of_hasDerivAt hr hx h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  have hs := hv.slope_le_of_hasDerivAt hx hr h hd
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
  linarith only [hs]

lemma B_concave_left : ConcaveOn ℝ (Icc 0 (T M)) (B P) := by
  have hc : ConcaveOn ℝ (Icc 0 (T M)) cos :=
    strictConcaveOn_cos_Icc.concaveOn.subset (Icc_subset_Icc (by linarith [pi_pos])
      ((T_bounds M).2.trans bCap_lt_half_pi).le) (convex_Icc _ _)
  exact ((hc.smul (C_pos M).le).sub (convexOn_const 1 (convex_Icc _ _))).congr
    (fun _ hy => (B_left P hy.2).symm)

lemma tangent_convex (r : ℝ) : ConvexOn ℝ (Icc 0 (T M)) (profileTangent P r) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b _ _ hab
  simp only [profileTangent, smul_eq_mul]
  apply le_of_eq
  linear_combination (deriv P.V_ext r * r - P.V_ext r) * hab

lemma tangent_R_deriv (hr : r ∈ Icc (T M) P.R_zero) :
    HasDerivAt (fun y => profileTangent P y P.R_zero)
      (deriv (deriv P.V_ext) r * (P.R_zero - r)) r := by
  have he := mem_ext P hr
  have hd := (differentiableAt_of_deriv_ne_zero (P.hV_ext_convex r he).ne').hasDerivAt
  exact ((V_hasDerivAt P he).fun_add
    (hd.fun_mul ((hasDerivAt_id' r).const_sub P.R_zero))).congr_deriv (by ring)

lemma tangent_R_strictMono :
    StrictMonoOn (fun r => profileTangent P r P.R_zero) (Icc (T M) P.R_zero) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hr => (tangent_R_deriv P hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  have hm := interior_subset hr
  rw [(tangent_R_deriv P hm).deriv]
  rw [interior_Icc] at hr
  exact mul_pos (P.hV_ext_convex r (mem_ext P hm)) (sub_pos.mpr hr.2)

namespace EndRegionBounds

variable {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

lemma tangent_zero_lt (hr : r ∈ Icc (T M) M.x_star) :
    profileTangent P r 0 < B P 0 := by
  have ht : 0 ≤ T M := by linarith [M.hr0_bounds]
  have hm := cert.arm_regular hr
  have hv := (B_bounds P ⟨hr.1, hm.2.trans (R_lt_F P).le⟩).2
  rw [B_regular P hm] at hv
  have hd := (abs_lt.mp (P.hV_ext_deriv_bound r (mem_ext P hm))).1
  rw [profileTangent, B_left P ht, cos_zero, mul_one]
  calc
    _ ≤ 0.074 + 0.22 * M.x_star := by
      linarith only [hv, mul_le_mul_of_nonneg_right hd.le (ht.trans hr.1), hr.2]
    _ < _ := by linarith only [cert.x_star_bounds.2, (C_bounds M).1]

lemma tangent_le_left (hr : r ∈ Icc (T M) M.x_star) (hx : x ∈ Icc 0 (T M)) :
    profileTangent P r x ≤ B P x := by
  have ht := hx.1.trans hx.2
  have hT := tangent_le_regular P (cert.arm_regular hr) (left_mem_Icc.mpr (T_lt_R P).le)
  have h := (tangent_convex P r).sub (B_concave_left P)
  exact sub_nonpos.mp ((h.le_on_segment (left_mem_Icc.mpr ht)
    (right_mem_Icc.mpr ht) (Icc_subset_segment hx)).trans
      (max_le (sub_nonpos.mpr (cert.tangent_zero_lt hr).le) (sub_nonpos.mpr hT)))

lemma tangent_contact_neg : profileTangent P M.x_star P.R_zero < 0 := by
  obtain ⟨rows, bits, hrows, _, _, _, test, _⟩ := cert.checks
  obtain ⟨_, hread⟩ := hrows.readsExt P _ (mem_ext P (Ioo_subset_Icc_self cert.x_star_regular))
  exact test _ (Ioo_subset_Icc_self cert.x_star_bounds) _ hread

lemma tangent_neg_after_R (hr : r ∈ Icc (T M) M.x_star) (hx : P.R_zero ≤ x) :
    profileTangent P r x < 0 := by
  have hm := (tangent_R_strictMono P).monotoneOn (cert.arm_regular hr)
    (Ioo_subset_Icc_self cert.x_star_regular) hr.2
  refine lt_of_le_of_lt ?_ (hm.trans_lt cert.tangent_contact_neg)
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (sub_le_sub hx le_rfl)
    (cert.arm_deriv_neg hr).le)

theorem tangent_le_B (hr : r ∈ Icc (T M) M.x_star) (hx : x ∈ Icc 0 π) :
    P.V_ext r + deriv P.V_ext r * (x - r) ≤ B P x := by
  rcases le_total x (T M) with ht | ht
  · exact cert.tangent_le_left hr ⟨hx.1, ht⟩
  rcases le_total x P.R_zero with hR | hR
  · exact tangent_le_regular P (cert.arm_regular hr) ⟨ht, hR⟩
  exact (cert.tangent_neg_after_R hr hR).le.trans (B_nonneg P ((cuts M).1.le.trans ht))

lemma positive_shift_tangent (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M))
    (hθ : θ ∈ tiltInterval (positive P r t)) :
    P.V_ext r - deriv P.V_ext r * θ ≤ B P (r - θ) := by
  have hx : r - θ ∈ Icc 0 π := (cert.positive_closed hr ht).tilt_phi_mem hθ
  simpa only [sub_right_comm r θ r, sub_self, zero_sub, mul_neg, ← sub_eq_add_neg] using
    cert.tangent_le_B hr hx

end EndRegionBounds
end DelaunayDirect.EndRegions
