import DelaunayChains.Switches.SwitchContact
import DelaunayChains.Switches.SwitchOuter

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable (S : ShootingBounds) {k q : ℝ}

theorem j_arg_eq_neg_sub_turn (k q : ℝ) :
    j_arg S.wfun k q = -k - d_turn S.wfun q := by
  unfold j_arg d_turn
  ring

def deltaG (k q : ℝ) : ℝ :=
  deriv (Z_of S.C S.T k_corr) k +
    rho_ratio S.wfun q * deriv (W_of S.C S.T k_corr) (j_arg S.wfun k q)

def deltaQ (k q : ℝ) : ℝ :=
  -deriv (rho_ratio S.wfun) q * W_of S.C S.T k_corr (j_arg S.wfun k q) +
    rho_ratio S.wfun q * deriv (d_turn S.wfun) q *
      deriv (W_of S.C S.T k_corr) (j_arg S.wfun k q)

def contactSegment (k q t : ℝ) : ℝ :=
  Phi_of S.C S.T k_corr S.wfun
    (S.g_star + t * (k - S.g_star)) (S.q_star + t * (q - S.q_star))

theorem contactSegment_zero (k q : ℝ) : contactSegment S k q 0 = 0 := by
  simpa only [contactSegment, zero_mul, add_zero] using S.hroot.2.2.2.2.1

theorem contactSegment_one (k q : ℝ) :
    contactSegment S k q 1 = Phi_of S.C S.T k_corr S.wfun k q := by
  simp only [contactSegment, one_mul, add_sub_cancel]

private theorem contact_coord {a b t : ℝ} (h : |b - a| ≤ 1 / 64) (ht : t ∈ Icc (0 : ℝ) 1) :
    |a + t * (b - a) - a| ≤ 1 / 64 := by
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h

private theorem contact_angle (hq : |q - S.q_star| ≤ 1 / 64) : q ∈ Ioo 0 π := by
  obtain ⟨hl, hu⟩ := abs_le.mp hq
  constructor <;> linarith [S.hq_star_box.1, S.hq_star_box.2, pi_gt_three]

variable {S} (B : BoxBounds S)
include B

theorem outerGap_eq_Phi_of_contact (hk : |k - S.g_star| ≤ 1 / 64)
    (hq : |q - S.q_star| ≤ 1 / 64) :
    outerGap S k q = Phi_of S.C S.T k_corr S.wfun k q := by
  obtain ⟨_, _, hs, hs', _⟩ := B.cert_outer_contact_convex k q hk hq
  rw [outerGap, ← j_arg_eq_neg_sub_turn, W_ext_eq_W ⟨hs.le, hs'.le⟩, Phi_of]

theorem phi_path_deriv {g r : ℝ → ℝ} {t g' r' : ℝ}
    (hg : HasDerivAt g g' t) (hr : HasDerivAt r r' t)
    (hk : |g t - S.g_star| ≤ 1 / 64) (hq : |r t - S.q_star| ≤ 1 / 64) :
    HasDerivAt (fun u => Phi_of S.C S.T k_corr S.wfun (g u) (r u))
      (deltaG S (g t) (r t) * g' + deltaQ S (g t) (r t) * r') t := by
  obtain ⟨hgl, hgu, hsl, hsu, _⟩ := B.cert_outer_contact_convex _ _ hk hq
  have hπ := contact_angle S hq
  have hZ := (Z_deriv_smooth S ⟨hgl, hgu⟩).differentiableAt.hasDerivAt.comp t hg
  have hρ := (rho_ratio_deriv S hπ).differentiableAt.hasDerivAt.comp t hr
  have hd := (d_turn_deriv S hπ).differentiableAt.hasDerivAt.comp t hr
  have hj : HasDerivAt (fun u => j_arg S.wfun (g u) (r u))
      (-g' - deriv (d_turn S.wfun) (r t) * r') t := by
    simp_rw [j_arg_eq_neg_sub_turn]
    exact hg.fun_neg.fun_sub hd
  have hs : j_arg S.wfun (g t) (r t) ∈ Ioo (-82 / 100 : ℝ) (31 / 100) :=
    ⟨by linarith only [hsl, S.hH_hi], hsu⟩
  have hW := (W_deriv_smooth S hs).differentiableAt.hasDerivAt.comp t hj
  refine (hZ.fun_sub (hρ.fun_mul hW)).congr_deriv ?_
  simp only [deltaG, deltaQ, Function.comp_apply]
  ring

theorem delta_partials_at_root :
    deltaG S S.g_star S.q_star = 0 ∧ deltaQ S S.g_star S.q_star = 0 := by
  obtain ⟨_, _, _, _, _, hg, hq⟩ := S.hroot
  have hk₀ : |S.g_star - S.g_star| ≤ 1 / 64 := by norm_num
  have hq₀ : |S.q_star - S.q_star| ≤ 1 / 64 := by norm_num
  constructor
  · have h := phi_path_deriv B (hasDerivAt_id' S.g_star)
      (hasDerivAt_const S.g_star S.q_star) hk₀ hq₀
    simpa only [mul_one, mul_zero, add_zero] using h.unique hg
  · have h := phi_path_deriv B (hasDerivAt_const S.q_star S.g_star)
      (hasDerivAt_id' S.q_star) hk₀ hq₀
    simpa only [mul_zero, zero_add, mul_one] using h.unique hq

theorem contactSegment_stationary (hk : |k - S.g_star| ≤ 1 / 64)
    (hq : |q - S.q_star| ≤ 1 / 64) :
    HasDerivAt (contactSegment S k q) 0 0 ∧
      DifferentiableOn ℝ (contactSegment S k q) (Icc 0 1) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    phi_path_deriv B ((hasDerivAt_mul_const (x := t) (k - S.g_star)).const_add S.g_star)
      ((hasDerivAt_mul_const (x := t) (q - S.q_star)).const_add S.q_star)
      (contact_coord hk ht) (contact_coord hq ht)
  refine ⟨?_, fun t ht => (hd t ht).differentiableAt.differentiableWithinAt⟩
  obtain ⟨hg₀, hq₀⟩ := delta_partials_at_root B
  refine (hd 0 (left_mem_Icc.mpr zero_le_one)).congr_deriv ?_
  simp only [zero_mul, add_zero, hg₀, hq₀]

theorem outerGap_pos_contact (hk : |k - S.g_star| ≤ 1 / 64)
    (hq : |q - S.q_star| ≤ 1 / 64) (hne : k ≠ S.g_star ∨ q ≠ S.q_star) :
    0 < outerGap S k q := by
  obtain ⟨_, _, _, _, hcurv⟩ := B.cert_outer_contact_convex k q hk hq
  obtain ⟨hd, hf⟩ := contactSegment_stationary B hk hq
  have h₂ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (deriv (contactSegment S k q)) t :=
    fun t ht => hcurv t ht hne
  have h := stationary_lt_of_deriv2_pos (convex_Icc _ _) hf.continuousOn h₂
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hd zero_ne_one
  rw [outerGap_eq_Phi_of_contact B hk hq]
  rwa [contactSegment_zero, contactSegment_one] at h

theorem outerGap_at_root : outerGap S S.g_star S.q_star = 0 := by
  rw [outerGap_eq_Phi_of_contact B (by norm_num) (by norm_num)]
  exact S.hroot.2.2.2.2.1

theorem outerGap_pos_large_of_ne (hk : k ∈ J_shoot) (hq : q ∈ Icc (1 / 16 : ℝ) L_pi2)
    (hne : k ≠ S.g_star ∨ q ≠ S.q_star) : 0 < outerGap S k q := by
  by_cases h : 1 / 64 < |k - S.g_star| ∨ 1 / 64 < |q - S.q_star|
  · exact B.cert_outer_pos_off_contact k hk q hq h
  simp only [not_or, not_lt] at h
  exact outerGap_pos_contact B h.1 h.2 hne

theorem outerGap_nonneg_large (hk : k ∈ J_shoot) (hq : q ∈ Icc (1 / 16 : ℝ) L_pi2) :
    0 ≤ outerGap S k q := by
  by_cases h : k = S.g_star ∧ q = S.q_star
  · rw [h.1, h.2, outerGap_at_root B]
  exact (outerGap_pos_large_of_ne B hk hq (not_and_or.mp h)).le

theorem outerGap_nonneg (hk : k ∈ J_shoot) (hq : q ∈ Icc 0 L_pi2) : 0 ≤ outerGap S k q := by
  rcases le_total q (1 / 16) with h | h
  · exact (outerGap_pos_small S hk ⟨hq.1, h⟩).le
  · exact outerGap_nonneg_large B hk ⟨h, hq.2⟩

theorem switchGap_nonneg_outer {z v : ℝ} (hq : q ∈ Ioc 0 L_pi2)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 ≤ switchGap B q (S.wfun q) z v :=
  switchGap_of_outer B hq
    (fun _ hk => outerGap_nonneg B (dual_domain B hk) (Ioc_subset_Icc_self hq)) hz hv

end

end DelaunayChains.Switches
