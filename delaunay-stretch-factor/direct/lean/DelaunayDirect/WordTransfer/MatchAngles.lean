import DelaunayDirect.DirectModel
import DelaunayDirect.WordTransfer.ReturnSine

namespace DelaunayDirect.WordTransfer

open DirectModel Real Set
open scoped Topology

variable {b c x y : ℝ}

theorem boxE_b_bounds (hE : (c, x, y) ∈ boxE) :
    0 < π - x - y ∧ π - x - y < 684 / 1000 := by
  obtain ⟨_, ⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hE
  constructor
  · linarith only [pi_gt_d4, hx', hy']
  · linarith only [pi_lt_d4, hx, hy]

theorem boxE_b_mem (hE : (c, x, y) ∈ boxE) : π - x - y ∈ Ioc 0 1 := by
  obtain ⟨hl, hu⟩ := boxE_b_bounds hE
  exact ⟨hl, hu.le.trans (by norm_num)⟩

private theorem return_extension (hb : b ∈ Ioc 0 1) : b ∈ Ioc 0 (106 / 100) :=
  ⟨hb.1, hb.2.trans (by norm_num)⟩

theorem return_angles (hb : b ∈ Ioc 0 1) :
    0 < R_b b ∧ R_b b < T_b b ∧ T_b b < P_pi2 := by
  obtain ⟨hl, hu⟩ := return_arcsin_bounds (return_extension hb)
  refine ⟨sub_pos.mpr hl, lt_add_of_pos_left _ hb.1, ?_⟩
  unfold T_b R_b P_pi2
  linarith only [hu]

private theorem return_sine_sum_ext (hb : b ∈ Ioc 0 (106 / 100)) :
    sin (T_b b) + sin (R_b b) = b := by
  have hm : (T_b b + R_b b) / 2 = arcsin (b / (2 * cos (b / 2))) := by
    unfold T_b R_b
    ring
  have hd : T_b b - R_b b = b := add_sub_cancel_right _ _
  rw [sin_add_sin, hm, hd, sin_arcsin' (Ioo_subset_Icc_self (return_argument_mem hb)),
    mul_comm 2, mul_assoc, div_mul_cancel₀ _ (return_den_pos hb).ne']

theorem return_sine_sum (hb : b ∈ Ioc 0 1) : sin (T_b b) + sin (R_b b) = b :=
  return_sine_sum_ext (return_extension hb)

theorem return_eq_iff (hb : b ∈ Ioc 0 1) {r : ℝ} (hr : r ∈ Icc 0 (P_pi2 - b)) :
    sin (b + r) + sin r = b ↔ r = R_b b := by
  obtain ⟨hR, _, hT⟩ := return_angles hb
  have hm : R_b b ∈ Icc 0 (P_pi2 - b) := ⟨hR.le, le_sub_iff_add_le'.mpr hT.le⟩
  constructor
  · intro h
    exact (strictMonoOn_returnSum hb.1).injOn hr hm (h.trans (return_sine_sum hb).symm)
  · rintro rfl
    exact return_sine_sum hb

theorem sin_T_b_pos (hb : b ∈ Ioc 0 1) : 0 < sin (T_b b) := by
  obtain ⟨hr, hrt, ht⟩ := return_angles hb
  exact sin_pos_of_pos_of_lt_pi (hr.trans hrt) (ht.trans (by unfold P_pi2; linarith [pi_pos]))

theorem d_ratio_mem (hb : b ∈ Ioc 0 1) : d_ratio b ∈ Ioo 0 1 := by
  obtain ⟨hr, hrt, ht⟩ := return_angles hb
  have hs := sin_T_b_pos hb
  have hrπ := (hrt.trans ht).trans (show P_pi2 < π by unfold P_pi2; linarith [pi_pos])
  exact ⟨div_pos (sin_pos_of_pos_of_lt_pi hr hrπ) hs,
    (div_lt_one hs).mpr (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) ht.le hrt)⟩

theorem differentiableAt_R_b (hb : b ∈ Ioc 0 1) : DifferentiableAt ℝ R_b b :=
  (differentiableAt_return_arcsin (return_extension hb)).fun_sub
    (differentiableAt_id.div_const 2)

theorem differentiableAt_T_b (hb : b ∈ Ioc 0 1) : DifferentiableAt ℝ T_b b :=
  differentiableAt_id.fun_add (differentiableAt_R_b hb)

theorem differentiableAt_d_ratio (hb : b ∈ Ioc 0 1) : DifferentiableAt ℝ d_ratio b :=
  (differentiableAt_R_b hb).sin.fun_div (differentiableAt_T_b hb).sin (sin_T_b_pos hb).ne'

theorem deriv_T_b (hb : b ∈ Ioc 0 1) : deriv T_b b = 1 + deriv R_b b :=
  ((hasDerivAt_id' b).fun_add (differentiableAt_R_b hb).hasDerivAt).deriv

private theorem return_cos_sum_pos (hb : b ∈ Ioc 0 1) : 0 < cos (T_b b) + cos (R_b b) := by
  obtain ⟨hr, hrt, ht⟩ := return_angles hb
  exact add_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht⟩)
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hrt.trans ht⟩)

theorem deriv_R_b (hb : b ∈ Ioc 0 1) :
    deriv R_b b = (1 - cos (T_b b)) / (cos (T_b b) + cos (R_b b)) := by
  have heq : (fun t => sin (T_b t) + sin (R_b t)) =ᶠ[𝓝 b] id := by
    filter_upwards [Ioo_mem_nhds hb.1 (show b < 106 / 100 by linarith [hb.2])] with t ht
    exact return_sine_sum_ext ⟨ht.1, ht.2.le⟩
  have hd := (differentiableAt_T_b hb).hasDerivAt.sin.fun_add
    (differentiableAt_R_b hb).hasDerivAt.sin
  have h := hd.unique ((hasDerivAt_id b).congr_of_eventuallyEq heq)
  rw [deriv_T_b hb] at h
  rw [eq_div_iff (return_cos_sum_pos hb).ne']
  linarith only [h]

theorem deriv_R_b_pos (hb : b ∈ Ioc 0 1) : 0 < deriv R_b b := by
  obtain ⟨hr, hrt, ht⟩ := return_angles hb
  have h := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl ht.le (hr.trans hrt)
  rw [cos_zero] at h
  rw [deriv_R_b hb]
  exact div_pos (sub_pos.mpr h) (return_cos_sum_pos hb)

theorem deriv_d_ratio (hb : b ∈ Ioc 0 1) :
    deriv d_ratio b =
      (cos (R_b b) * deriv R_b b - d_ratio b * cos (T_b b) * deriv T_b b) / sin (T_b b) := by
  have ht := (differentiableAt_T_b hb).hasDerivAt.sin
  have heq : (fun t => d_ratio t * sin (T_b t)) =ᶠ[𝓝 b] fun t => sin (R_b t) := by
    filter_upwards [ht.continuousAt.eventually_ne (sin_T_b_pos hb).ne'] with t h
    exact div_mul_cancel₀ _ h
  have hd := (differentiableAt_d_ratio hb).hasDerivAt.fun_mul ht
  have h := hd.unique ((differentiableAt_R_b hb).hasDerivAt.sin.congr_of_eventuallyEq heq)
  rw [eq_div_iff (sin_T_b_pos hb).ne']
  linarith only [h]

end DelaunayDirect.WordTransfer
