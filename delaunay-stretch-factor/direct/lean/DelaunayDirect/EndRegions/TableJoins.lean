import DelaunayDirect.EndRegions.TableArm

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Real Set Topology

namespace SignedTable

variable (M : MatchingRootBounds)

lemma return_direction : M.x_star + bStar M = π - M.y_star := by
  unfold bStar
  ring

lemma return_v : M.x_star + TStar M = π - M.y_star + RStar M := by
  rw [← return_direction M, add_assoc, ← TStar_sub_RStar M, sub_add_cancel]

lemma return_cos_sum :
    cos (M.x_star + TStar M) + cos (M.y_star + RStar M) =
      -2 * sin M.y_star * sin (RStar M) := by
  rw [return_v, sub_add, cos_pi_sub, cos_sub, cos_add]
  ring

lemma return_sin_sub :
    sin (M.x_star + TStar M) - sin (M.y_star + RStar M) =
      -2 * cos M.y_star * sin (RStar M) := by
  rw [return_v, sub_add, sin_pi_sub, sin_sub, sin_add]
  ring

end SignedTable

open SignedTable

namespace EndRegionBounds

variable {M : MatchingRootBounds} {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

lemma d_ratio_pos : 0 < d_ratio (bStar M) :=
  lt_trans (by norm_num) cert.d_ratio_bounds.1

theorem return_balance :
    aStar P M.x_star / d_ratio (bStar M) + aStar P M.y_star = sin M.y_star ∧
    P.V_ext M.x_star / d_ratio (bStar M) =
      1 - M.C_circ * cos M.y_star + P.V_ext M.y_star := by
  obtain ⟨V, hv, contact, hy, hd, _, he, _⟩ := cert.closed_strip
  have core := stripBox_core M.ha0_root ((contact.unique_min _).mpr rfl).1
  have agree {r : ℝ} (hr : r ∈ Ioo (T M) (135 / 100)) :
      V M.C_circ =ᶠ[𝓝 r] P.V_ext := by
    have hn : domExt M.a0 ∈ 𝓝 r := Icc_mem_nhds hr.1 (hr.2.trans (by norm_num))
    filter_upwards [hn] with u hu using he hu
  have hx' := agree core.hx
  have hy' := agree (hy ▸ core.hy : M.y_star ∈ Ioo (T M) (135 / 100))
  have hp : p₀ (TStar M) = d_ratio (bStar M) := by
    rw [p₀, hd]
    rfl
  have diff := (regularODE_core_differentiable M.ha0_root contact.mem_boxI
    (hv _ contact.mem_boxI)).1
  have hj := (stripGap_hasDerivAt_x _ diff core).unique contact.zero.2.1
  have hz := contact.zero.1
  rw [stripJx, coreG', hy, hp, hx'.deriv_eq, hy'.deriv_eq] at hj
  rw [core.gap_eq, G_of, hy, hp, hx'.eq_of_nhds, hy'.eq_of_nhds] at hz
  constructor
  · rw [← eq_sub_iff_add_eq, div_eq_iff cert.d_ratio_pos.ne', aStar, aStar]
    field_simp [(C_pos M).ne']
    linear_combination -hj
  · rw [div_eq_iff cert.d_ratio_pos.ne', mul_comm]
    exact sub_eq_zero.mp hz

private lemma return_cross {x y : ℝ} (h : x / d_ratio (bStar M) = y) :
    sin (TStar M) * x = sin (RStar M) * y := by
  have ht := cert.x_trial_bounds.2 (right_mem_Icc.mpr cert.x_trial_bounds.1.le)
  have hs := sin_pos_on_cap (lowerAngle_mem_cap (M := M) (Ioo_subset_Ioc_self ht))
  rw [(div_eq_iff cert.d_ratio_pos.ne').mp h, mul_comm y, ← mul_assoc, d_ratio,
    mul_div_cancel₀ _ hs.ne']

theorem H_join : H P M.x_star (TStar M) = -H P M.y_star (RStar M) := by
  have ha := cert.return_cross (eq_sub_of_add_eq cert.return_balance.1)
  unfold H
  linear_combination return_cos_sum M + 2 * ha

theorem k_join : k P M.x_star (TStar M) = k P M.y_star (RStar M) := by
  have hv := cert.return_cross cert.return_balance.2
  unfold k
  linear_combination -(TStar_sub_RStar M) + cert.return_sine_sum -
    M.C_circ * return_sin_sub M + 2 * hv

end EndRegionBounds
end DelaunayDirect.EndRegions
