import DelaunayChains.Switches.SwitchTurn

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable (S : ShootingBounds) {x q : ℝ}

theorem V_deriv_smooth (hx : x ∈ Ioo (-82 / 100 : ℝ) (31 / 100)) :
    HasDerivAt (V_of S.C S.T k_corr) (P0_fun S.C x (S.T x)) x := by
  have hx' : x ∈ Ioo (-88 / 100 : ℝ) (31 / 100) := ⟨by linarith [hx.1], hx.2⟩
  have h := (profile_deriv S (Ioo_subset_Icc_self hx')).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx.1] with y hy
  rw [V_of, k_corr_eq_zero (le_of_lt hy), add_zero]

theorem Z_deriv_smooth (hx : x ∈ Ioo (-82 / 100 : ℝ) (31 / 100)) :
    HasDerivAt (Z_of S.C S.T k_corr) (P0_fun S.C x (S.T x) - A_coef S.C x) x :=
  ((V_deriv_smooth S hx).sub_const 1).fun_sub ((hasDerivAt_sin x).const_mul S.C)

theorem W_deriv_smooth (hx : x ∈ Ioo (-82 / 100 : ℝ) (31 / 100)) :
    HasDerivAt (W_of S.C S.T k_corr) (P0_fun S.C x (S.T x) + A_coef S.C x) x :=
  ((V_deriv_smooth S hx).add_const 1).fun_add ((hasDerivAt_sin x).const_mul S.C)

theorem rho_ratio_deriv (hq : q ∈ Ioo 0 π) :
    HasDerivAt (rho_ratio S.wfun)
      ((cos (S.wfun q) * deriv S.wfun q - rho_ratio S.wfun q * cos q) / sin q) q := by
  have hs := sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have hw := (wfun_deriv S hq).differentiableAt.hasDerivAt
  refine (hw.sin.fun_div (hasDerivAt_sin q) hs.ne').congr_deriv ?_
  unfold rho_ratio
  field_simp

theorem stationary_lt_of_deriv2_pos {D : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}
    (hD : Convex ℝ D) (hf : ContinuousOn f D) (h₂ : ∀ t ∈ D, 0 < deriv (deriv f) t)
    (hx : x ∈ D) (hy : y ∈ D) (hd : HasDerivAt f 0 x) (hne : x ≠ y) :
    f x < f y := by
  have h := strictConvexOn_of_deriv2_pos' hD hf h₂
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact (slope_pos_iff_of_le hxy.le).mp (h.lt_slope_of_hasDerivAt hx hy hxy hd)
  · exact (slope_neg_iff_of_le hyx.le).mp (h.slope_lt_of_hasDerivAt hy hx hyx hd)

end

end DelaunayChains.Switches
