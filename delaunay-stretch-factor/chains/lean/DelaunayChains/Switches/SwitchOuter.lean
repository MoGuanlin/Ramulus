import DelaunayChains.Switches.SwitchTurn

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable (S : ShootingBounds) {k q s : ℝ}

theorem W_ext_clamp (s : ℝ) :
    S.W_ext s = W_of S.C S.T k_corr (max (-S.H) (min s (31 / 100))) +
      2 * S.C * (sin (max (31 / 100) s) - sin (31 / 100)) := by
  have hH : -S.H ≤ 31 / 100 := by linarith [S.hH_lo]
  rcases le_or_gt s (-S.H) with h | h
  · rw [ShootingBounds.W_ext, ite_eq_left h, min_eq_left (h.trans hH),
      max_eq_left h, max_eq_left (h.trans hH), S.hroot.2.2.2.1]
    ring
  rcases le_or_gt s (31 / 100) with ht | ht
  · rw [W_ext_eq_W ⟨h.le, ht⟩, min_eq_left ht, max_eq_right h.le, max_eq_left ht]
    ring
  rw [ShootingBounds.W_ext, ite_eq_right h.not_ge, ite_eq_right ht.not_ge,
    min_eq_right ht.le, max_eq_right hH, max_eq_right ht.le]

private theorem clamp_mem (s : ℝ) : max (-S.H) (min s (31 / 100)) ∈ J_shoot :=
  ⟨le_max_of_le_left (by linarith [S.hH_hi]), max_le (by linarith [S.hH_lo]) (min_le_right _ _)⟩

theorem W_ext_continuous : Continuous S.W_ext := by
  have hV : ContinuousOn (fun x => V0_fun S.C x (S.T x)) J_shoot :=
    fun _ hx => (profile_deriv S hx).continuousWithinAt
  have hW : ContinuousOn (W_of S.C S.T k_corr) J_shoot := by
    unfold W_of V_of k_corr B_coef
    fun_prop
  have hc : Continuous (fun s => W_of S.C S.T k_corr (max (-S.H) (min s (31 / 100)))) :=
    hW.comp_continuous (by fun_prop) (clamp_mem S)
  rw [funext (W_ext_clamp S)]
  exact hc.add (by fun_prop)

theorem W_ext_monotone : MonotoneOn S.W_ext (Iic L_pi2) := by
  intro x _ y hy hxy
  have hsin : sin (max (31 / 100) x) ≤ sin (max (31 / 100) y) :=
    sin_le_sin_of_le_of_le_pi_div_two
      (le_max_of_le_left (by linarith [pi_pos])) (max_le (by linarith [two_le_pi]) hy)
      (max_le_max_left _ hxy)
  rw [W_ext_clamp, W_ext_clamp]
  exact add_le_add ((W_strictMono S).monotoneOn (clamp_mem S x) (clamp_mem S y)
    (max_le_max_left _ (min_le_min_right _ hxy)))
    (mul_le_mul_of_nonneg_left (sub_le_sub hsin le_rfl) (mul_nonneg (by norm_num) (level_pos S).le))

theorem W_ext_lt_five (hs : s ≤ 88 / 100) : S.W_ext s < 5 := by
  have ht : (88 / 100 : ℝ) ≤ L_pi2 := by unfold L_pi2; linarith [two_le_pi]
  refine ((W_ext_monotone S) (hs.trans ht) ht hs).trans_lt ?_
  rw [ShootingBounds.W_ext, ite_eq_right (by linarith [S.hH_lo]), ite_eq_right (by norm_num)]
  exact S.hWe_top_lt_five

def outerGap (k q : ℝ) : ℝ :=
  Z_of S.C S.T k_corr k - rho_ratio S.wfun q * S.W_ext (-k - d_turn S.wfun q)

theorem outer_turn_bounds (hq : q ∈ Icc 0 L_pi2) :
    0 ≤ d_turn S.wfun q ∧ d_turn S.wfun q ≤ d_turn S.wfun L_pi2 ∧
      d_turn S.wfun L_pi2 < 129 / 100 := by
  have hL : L_pi2 ≤ L_pi2 + S.H := le_add_of_nonneg_right S.hH_root.1.le
  have h := Icc_subset_Icc_right hL hq
  exact ⟨d_turn_nonneg S h, d_turn_monotone S h ⟨pi_div_two_pos.le, hL⟩ hq.2, S.hd_halfpi_hi⟩

theorem outer_arg_mem (hk : k ∈ J_shoot) (hq : q ∈ Icc 0 L_pi2) :
    -k - d_turn S.wfun q ∈ Icc (-160 / 100 : ℝ) (88 / 100) := by
  obtain ⟨h₀, hL, h₁⟩ := outer_turn_bounds S hq
  constructor <;> linarith [hk.1, hk.2]

section Projection

variable {S} (B : BoxBounds S) {x z v : ℝ}

theorem neg_dual_le_Bo (hx : 0 ≤ x) (hz : z ∈ Icc (0 : ℝ) 1) :
    -S.R_dual B.b_zero z ≤ Bo B x z := by
  rw [Bo_of_nonneg B x hz.1]
  have h := mul_nonneg (pow_nonneg hx 3) (D_nonneg B hz)
  unfold ShootingBounds.D_dual at h ⊢
  linarith only [h]

theorem outer_support (hx : 0 ≤ x) (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ k ∈ Icc B.b_zero (31 / 100), V_of S.C S.T k_corr k + z * B_coef S.C k ≤ f B (-x) z := by
  rw [f, ite_eq_left (neg_nonpos.mpr hx), neg_neg]
  rcases le_total z 0 with h | h
  · obtain ⟨g, hg, he, _⟩ := dual_min B (-z)
    refine ⟨g, hg, ?_⟩
    rw [Bo, ite_eq_left h, he, B_coef]
    exact le_of_eq (by ring)
  have hb := left_mem_Icc.mpr (b_mem B).2
  refine ⟨B.b_zero, hb, le_trans ?_ (neg_dual_le_Bo B hx ⟨h, hz.2⟩)⟩
  have hR := dual_le B z hb
  rw [B.hb_zero] at hR
  rw [B.hb_zero, B_coef]
  linarith only [hR]

theorem outerGap_le_switchGap (hq : q ∈ Ioc 0 L_pi2)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∃ k ∈ Icc B.b_zero (31 / 100), outerGap S k q ≤ switchGap B q (S.wfun q) z v := by
  have hx : 0 ≤ cos q := cos_nonneg_of_mem_Icc ⟨by linarith [hq.1, pi_pos], hq.2⟩
  obtain ⟨k, hk, h⟩ := outer_support B hx hz
  have hs := outer_arg_mem S (dual_domain B hk) (Ioc_subset_Icc_self hq)
  have hqe := Ioc_subset_Ioc_right (le_add_of_nonneg_right S.hH_root.1.le) hq
  refine ⟨k, hk, le_trans ?_ (switchGap_lower B hqe hv hs)⟩
  unfold outerGap Z_of B_coef
  unfold B_coef at h
  linarith only [h]

theorem switchGap_of_outer (hq : q ∈ Ioc 0 L_pi2)
    (h : ∀ k ∈ Icc B.b_zero (31 / 100), 0 ≤ outerGap S k q)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 ≤ switchGap B q (S.wfun q) z v := by
  obtain ⟨k, hk, hle⟩ := outerGap_le_switchGap B hq hz hv
  exact (h k hk).trans hle

end Projection

theorem rho_small (hq : q ∈ Icc (0 : ℝ) (1 / 16)) :
    0 ≤ rho_ratio S.wfun q ∧ rho_ratio S.wfun q ≤ q ^ 2 / (6 - q ^ 2) ∧
      q ^ 2 / (6 - q ^ 2) ≤ 1 / 1535 := by
  rcases hq.1.eq_or_lt with h | h
  · rw [← h]
    norm_num [rho_ratio, S.hwfun_zero]
  have hπ : q < π := by linarith [hq.2, pi_gt_three]
  have hw := S.hwfun_spec q h hπ
  have hwle : S.wfun q ≤ q - sin q := by
    rw [← hw.2.2]
    exact le_add_of_nonneg_right (sin_pos_of_pos_of_lt_pi hw.1 (hw.2.1.trans hπ)).le
  have hcub := sin_ge_sub_cube h.le
  have hwcub : S.wfun q ≤ q ^ 3 / 6 := by linarith only [hwle, hcub]
  have hsq := pow_le_pow_left₀ h.le hq.2 2
  have hden : 0 < 6 - q ^ 2 := by linarith only [hsq]
  refine ⟨(ratio_pos hπ hw).le, ?_, (div_le_iff₀ hden).mpr (by linarith only [hsq])⟩
  rw [rho_ratio, div_le_div_iff₀ (sin_pos_of_pos_of_lt_pi h hπ) hden]
  calc
    _ ≤ q ^ 3 / 6 * (6 - q ^ 2) :=
      mul_le_mul_of_nonneg_right ((sin_le hw.1.le).trans hwcub) hden.le
    _ = q ^ 2 * (q - q ^ 3 / 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcub (sq_nonneg q)

theorem Z_gt_one_div_250 (hk : k ∈ J_shoot) : 1 / 250 < Z_of S.C S.T k_corr k := by
  unfold Z_of V_of k_corr
  linarith only [S.hshape_Z0_pos k hk, le_max_left (0 : ℝ) (-k - 82 / 100)]

theorem outerGap_pos_small (hk : k ∈ J_shoot) (hq : q ∈ Icc (0 : ℝ) (1 / 16)) :
    0 < outerGap S k q := by
  have hL : (1 / 16 : ℝ) ≤ L_pi2 := by unfold L_pi2; linarith [two_le_pi]
  have hs := outer_arg_mem S hk (Icc_subset_Icc_right hL hq)
  obtain ⟨hr, h₁, h₂⟩ := rho_small S hq
  have hW := mul_le_mul_of_nonneg_left (W_ext_lt_five S hs.2).le hr
  unfold outerGap
  linarith only [Z_gt_one_div_250 S hk, hW, h₁.trans h₂]

theorem switchGap_pos_small {S : ShootingBounds} (B : BoxBounds S) {z v : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) (1 / 16)) (hz : z ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 < switchGap B q (S.wfun q) z v := by
  have hL : (1 / 16 : ℝ) ≤ L_pi2 := by unfold L_pi2; linarith [two_le_pi]
  obtain ⟨k, hk, hle⟩ := outerGap_le_switchGap B (Ioc_subset_Ioc_right hL hq) hz hv
  exact (outerGap_pos_small S (dual_domain B hk) (Ioc_subset_Icc_self hq)).trans_le hle

end

end DelaunayChains.Switches
