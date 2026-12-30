import DelaunayChains.Switches.SlideAngle

namespace DelaunayChains.Switches

open ODEModel Real Set Filter Topology

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) {u v : ℝ}

theorem R_slope_bounds (h : u < v) :
    -B_coef S.C (dualAngle B v) ≤ slope (S.R_dual B.b_zero) u v ∧
    slope (S.R_dual B.b_zero) u v ≤ -B_coef S.C (dualAngle B u) := by
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)]
  constructor
  · rw [R_eq_objective B v, dualObjective, B_coef]
    linarith only [dual_le B u (dualAngle_mem B v)]
  · rw [R_eq_objective B u, dualObjective, B_coef]
    linarith only [dual_le B v (dualAngle_mem B u)]

theorem R_dual_deriv (u : ℝ) :
    HasDerivAt (S.R_dual B.b_zero) (-B_coef S.C (dualAngle B u)) u := by
  have hc : ContinuousAt (fun v => -B_coef S.C (dualAngle B v)) u := by
    have ha := dualAngle_continuous B
    unfold B_coef
    fun_prop
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hl : ∀ᶠ v in 𝓝[<] u, -B_coef S.C (dualAngle B u) ≤ slope (S.R_dual B.b_zero) u v ∧
        slope (S.R_dual B.b_zero) u v ≤ -B_coef S.C (dualAngle B v) := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [slope_comm]
      exact R_slope_bounds B hv
    obtain ⟨lo, hi⟩ := eventually_and.mp hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc.continuousWithinAt lo hi
  · have hr := (eventually_mem_nhdsWithin (a := u) (s := Ioi u)).mono
      (fun _ hv => R_slope_bounds B hv)
    obtain ⟨lo, hi⟩ := eventually_and.mp hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc.continuousWithinAt tendsto_const_nhds lo hi

theorem D_dual_deriv (u : ℝ) :
    HasDerivAt (S.D_dual B.b_zero) (-1 - B_coef S.C (dualAngle B u)) u := by
  refine ((R_dual_deriv B u).fun_sub (hasDerivAt_id' u)).congr_deriv ?_
  ring

theorem R_deriv_continuous : Continuous (deriv (S.R_dual B.b_zero)) := by
  rw [funext fun u => (R_dual_deriv B u).deriv]
  have ha := dualAngle_continuous B
  unfold B_coef
  fun_prop

theorem D_deriv_continuous : Continuous (deriv (S.D_dual B.b_zero)) := by
  rw [funext fun u => (D_dual_deriv B u).deriv]
  have ha := dualAngle_continuous B
  unfold B_coef
  fun_prop

theorem D_dual_concave : ConcaveOn ℝ univ (S.D_dual B.b_zero) := by
  refine Antitone.concaveOn_univ_of_deriv (fun u => (D_dual_deriv B u).differentiableAt) ?_
  intro u v huv
  rw [(D_dual_deriv B u).deriv, (D_dual_deriv B v).deriv]
  have hu := dual_domain B (dualAngle_mem B u)
  have hv := dual_domain B (dualAngle_mem B v)
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1, two_le_pi])
    (by linarith [hv.2, two_le_pi]) (dualAngle_monotone B huv)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hs (level_pos S).le) _

theorem D_eq_at_angle (u : ℝ) : S.D_dual B.b_zero u =
    V_of S.C S.T k_corr (dualAngle B u) + u * (-1 - B_coef S.C (dualAngle B u)) := by
  rw [ShootingBounds.D_dual, R_eq_objective, dualObjective, B_coef]
  ring

theorem D_graph_at_slope {g : ℝ} (hg : g ∈ Icc B.b_zero (31 / 100))
    (hu : u ∈ Icc (leftSlope S g) (rightSlope S g)) :
    S.D_dual B.b_zero u = V_of S.C S.T k_corr g + u * (-1 - B_coef S.C g) ∧
    HasDerivAt (S.D_dual B.b_zero) (-1 - B_coef S.C g) u := by
  have he := (dualAngle_eq_iff B).mpr (show SlopeCondition B u g from
    ⟨hg, fun _ => hu.1, fun _ => hu.2⟩)
  rw [← he]
  exact ⟨D_eq_at_angle B u, D_dual_deriv B u⟩

theorem D_one_gt : 1 / 250 < S.D_dual B.b_zero 1 := by
  rw [D_eq_at_angle, V_of, k_corr]
  linarith only [S.hshape_Z0_pos _ (dual_domain B (dualAngle_mem B 1)),
    le_max_left (0 : ℝ) (-dualAngle B 1 - 82 / 100)]

end

end DelaunayChains.Switches
