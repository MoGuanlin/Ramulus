import DelaunayChains.Switches.SwitchCentral
import DelaunayChains.Switches.SwitchOuterContact
import DelaunayChains.Switches.SwitchGeometry

namespace DelaunayChains.Switches

open ODEModel Interfaces Real Set

noncomputable section

variable (S : ShootingBounds) {q : ℝ}

def centralContact (q : ℝ) : ℝ :=
  -W_of S.C S.T k_corr (centralK₀ S q) -
    rho_ratio S.wfun q * W_of S.C S.T k_corr (centralS₀ S q)

theorem rho_ratio_at_end : rho_ratio S.wfun (L_pi2 + S.H) = 1 := by
  rw [rho_ratio, wfun_at_end, L_pi2, sin_pi_div_two_sub, add_comm (π / 2),
    sin_add_pi_div_two, S.hH_root.2.2, div_self S.hH_root.1.ne']

theorem centralContact_at_end : centralContact S (L_pi2 + S.H) = 0 := by
  rw [centralContact, centralK₀_at_end, centralS₀_at_end, S.hroot.2.2.2.1, mul_zero, neg_zero,
    sub_zero]

theorem centralContact_deriv (hq : q ∈ Icc L_pi2 (L_pi2 + S.H))
    (hk : -82 / 100 < centralK₀ S q) :
    HasDerivAt (centralContact S)
      (-(deriv (W_of S.C S.T k_corr) (centralK₀ S q) * (1 / 2 - deriv (d_turn S.wfun) q)) -
        deriv (rho_ratio S.wfun) q * W_of S.C S.T k_corr (centralS₀ S q) +
        rho_ratio S.wfun q * deriv (W_of S.C S.T k_corr) (centralS₀ S q) / 2) q := by
  have hπ := central_angle S hq
  have hk' : centralK₀ S q ∈ Ioo (-82 / 100 : ℝ) (31 / 100) :=
    ⟨hk, by linarith only [centralK₀_le S hq, S.hH_root.1]⟩
  have hs := centralS₀_mem S hq
  have hs' : centralS₀ S q ∈ Ioo (-82 / 100 : ℝ) (31 / 100) :=
    ⟨by linarith only [hs.1, S.hH_hi], hs.2⟩
  have hds : HasDerivAt (centralS₀ S) (-1 / 2) q :=
    ((hasDerivAt_id' q).const_sub (L_pi2 - S.H)).div_const 2
  have hWk := (W_deriv_smooth S hk').differentiableAt.hasDerivAt.comp q (centralK₀_deriv S hπ)
  have hWs := (W_deriv_smooth S hs').differentiableAt.hasDerivAt.comp q hds
  have hρ := (rho_ratio_deriv S hπ).differentiableAt.hasDerivAt
  refine (hWk.fun_neg.fun_sub (hρ.fun_mul hWs)).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem centralContact_stationary : HasDerivAt (centralContact S) 0 (L_pi2 + S.H) := by
  have he : L_pi2 + S.H ∈ Icc L_pi2 (L_pi2 + S.H) :=
    right_mem_Icc.mpr (le_add_of_nonneg_right S.hH_root.1.le)
  have hk : -82 / 100 < centralK₀ S (L_pi2 + S.H) := by
    rw [centralK₀_at_end]
    linarith only [S.hH_hi]
  refine (centralContact_deriv S he hk).congr_deriv ?_
  rw [centralK₀_at_end, centralS₀_at_end, (d_turn_deriv_at_end S).deriv, rho_ratio_at_end,
    S.hroot.2.2.2.1]
  ring

variable {S} (B : BoxBounds S)

theorem centralGap_eq_contact (hk : B.b_zero ≤ centralK₀ S q) :
    centralGap B q = centralContact S q := by
  rw [centralGap, centralK, max_eq_right hk, central_reflect₀, centralContact]

theorem centralGap_at_end : centralGap B (L_pi2 + S.H) = 0 := by
  rw [centralGap_eq_contact B, centralContact_at_end]
  rw [centralK₀_at_end]
  linarith only [B.hb_mem.2, S.hH_hi]

theorem centralGap_deriv_at_end : HasDerivAt (centralGap B) 0 (L_pi2 + S.H) := by
  have hk : B.b_zero < centralK₀ S (L_pi2 + S.H) := by
    rw [centralK₀_at_end]
    linarith only [B.hb_mem.2, S.hH_hi]
  have he : L_pi2 + S.H ∈ Ioo 0 π := ⟨add_pos pi_div_two_pos S.hH_root.1, switch_end_lt_pi S⟩
  have hc := (centralK₀_deriv S he).continuousAt
  refine (centralContact_stationary S).congr_of_eventuallyEq ?_
  filter_upwards [hc (Ioi_mem_nhds hk)] with r hr
  exact centralGap_eq_contact B (le_of_lt hr)

theorem centralGap_pos_near (hq : q ∈ Ico (L_pi2 + S.H - 1 / 32) (L_pi2 + S.H)) :
    0 < centralGap B q := by
  let D := Icc (L_pi2 + S.H - 1 / 32) (L_pi2 + S.H)
  have he : L_pi2 + S.H ∈ D := right_mem_Icc.mpr (sub_le_self _ (by norm_num))
  have hq' : q ∈ D := Ico_subset_Icc_self hq
  have hsub : D ⊆ Icc L_pi2 (L_pi2 + S.H) := Icc_subset_Icc_left (by linarith only [S.hH_lo])
  have hc : ContinuousOn (centralContact S) D := by
    intro r hr
    have hk := (B.cert_central1_convex_near_qe r hr).2.1
    exact (centralContact_deriv S (hsub hr) hk).continuousAt.continuousWithinAt
  have h₂ : ∀ r ∈ D, 0 < deriv (deriv (centralContact S)) r :=
    fun r hr => (B.cert_central1_convex_near_qe r hr).2.2
  have h := stationary_lt_of_deriv2_pos (convex_Icc _ _) hc h₂ he hq'
    (centralContact_stationary S) hq.2.ne'
  rw [centralGap_eq_contact B (B.cert_central1_convex_near_qe q hq').1.le]
  rwa [centralContact_at_end] at h

theorem centralGap_pos_of_lt_end (hq : q ∈ Ico L_pi2 (L_pi2 + S.H)) : 0 < centralGap B q := by
  rcases le_total q (L_pi2 + S.H - 1 / 32) with h | h
  · rw [centralGap, central_reflect]
    exact B.cert_central1_pos_off_qe q ⟨hq.1, h⟩
  · exact centralGap_pos_near B ⟨h, hq.2⟩

theorem centralGap_nonneg (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) : 0 ≤ centralGap B q := by
  rcases hq.2.eq_or_lt with h | h
  · rw [h, centralGap_at_end]
  · exact (centralGap_pos_of_lt_end B ⟨hq.1, h⟩).le

theorem switchGap_nonneg_central {z v : ℝ} (hq : q ∈ Icc L_pi2 (L_pi2 + S.H))
    (hz : z ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 ≤ switchGap B q (S.wfun q) z v :=
  switchGap_of_central B hq (centralGap_nonneg B hq) hz hv

theorem switchGap_nonneg_reduced (q : ℝ) (hq : q ∈ Ioc 0 (L_pi2 + S.H))
    (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 ≤ switchGap B q (S.wfun q) z v := by
  rcases le_total q L_pi2 with h | h
  · exact switchGap_nonneg_outer B ⟨hq.1, h⟩ hz hv
  · exact switchGap_nonneg_central B ⟨h, hq.2⟩ hz hv

theorem switchGap_nonneg {w z v : ℝ} (hq : q < π) (hw : IsSwitchAngle q w)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 ≤ switchGap B q w z v :=
  switchGap_of_reduced B (switchGap_nonneg_reduced B) hq hw hz hv

theorem change_sign (σ : Bool) (γ ψ θ J : ℝ) (hθ : 0 < θ) (hπ : θ < π)
    (hJ : IsSwitchForward θ J) (hi : SignedDomain σ γ ψ θ) (ho : SignedDomain (!σ) γ ψ J) :
    potential B σ γ ψ θ ≤ potential B (!σ) γ ψ J :=
  change_sign_of_reduced B (switchGap_nonneg_reduced B) σ γ ψ θ J hθ hπ hJ hi ho

end

end DelaunayChains.Switches
