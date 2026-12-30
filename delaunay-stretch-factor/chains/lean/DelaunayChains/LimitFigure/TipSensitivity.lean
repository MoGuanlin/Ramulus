import DelaunayChains.LimitFigure.MismatchSensitivity
import DelaunayChains.LimitFigure.TipCalibration

namespace DelaunayChains.LimitFigure.RunTemplates

open ODEModel Real Set Filter
open scoped Topology

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem dotW_j : dotW fig p.C p.j = dotZ fig p.C p.j - 2 * sin p.u := by
  have hj : p.j ∈ J_anchor fig.H := j_mem_anchor fig p.hB
  rw [dotW_eq fig p.hC hj, ← p.neg_j, sin_neg, mul_neg, sub_neg_eq_add]

theorem M_dot_endpoint : p.M.h p.g * dotZ fig p.C p.g = (p.M.A p.g).re :=
  p.M_mul_dotZ (right_mem_Icc.mpr (p.order.1.trans p.order.2).le)

theorem U_mul_dotZ {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.h x * dotZ fig p.C x =
      sin p.w * dotW fig p.C p.j + ((p.AU x).re - p.E.re) := by
  have h := p.isRun_U.scalar.matched_dotZ fig p.hC (p.U_subset_M.trans p.M_subset_anchor)
    (fun _ _ => rfl) hx
  change p.U.h x * dotZ fig p.C x - (p.AU x).re =
    p.U.h p.j * dotZ fig p.C p.j - (p.AU p.j).re at h
  rw [p.U_initial.1, p.U_initial.2.1] at h
  rw [p.dotW_j]
  linear_combination h - p.Df_re_sub_E_re

theorem U_dot_endpoint :
    p.U.h p.g * dotZ fig p.C p.g =
      sin p.w * dotW fig p.C p.j + ((p.AU p.g).re - p.E.re) :=
  p.U_mul_dotZ (right_mem_Icc.mpr p.order.2.le)

theorem D_C_mul_R_sin :
    D_C fig p.C (p.g, p.q) * (p.R * sin p.q) = (1 - p.κ) * p.T.re := by
  have hρ : rho_ratio fig.wfun p.q * sin p.q = sin p.w :=
    div_mul_cancel₀ _ p.sin_q_pos.ne'
  have hM := p.M_dot_endpoint
  have hU := p.U_dot_endpoint
  rw [← p.R_mul_sin] at hM
  rw [← p.κ_mul_sin] at hU
  calc
    _ = (1 - p.κ) * (p.M.A p.g).re + p.R * ((p.AU p.g).re - p.E.re) := by
      rw [D_C_eq fig p.hC p.hB]
      change (dotZ fig p.C p.g - rho_ratio fig.wfun p.q * dotW fig p.C p.j) *
        (p.R * sin p.q) = _
      linear_combination (1 - p.κ) * hM + p.R * hU - p.R * dotW fig p.C p.j * hρ
    _ = _ := by rw [p.T_re, mul_add, mul_div_cancel₀ _ (sub_pos.mpr p.κ_lt_one).ne']

theorem D_C_eq_tip :
    D_C fig p.C (p.g, p.q) = (1 - p.κ) * p.T.re / (p.R * sin p.q) :=
  (eq_div_iff (mul_pos p.R_pos p.sin_q_pos).ne').mpr p.D_C_mul_R_sin

theorem T_re_eq_D_C :
    p.T.re = p.R * sin p.q / (1 - p.κ) * D_C fig p.C (p.g, p.q) := by
  rw [div_mul_eq_mul_div, eq_div_iff (sub_pos.mpr p.κ_lt_one).ne',
    mul_comm p.T.re, ← p.D_C_mul_R_sin, mul_comm]

theorem T_re_pos : 0 < p.T.re := by
  rw [p.T_re_eq_D_C]
  exact mul_pos (div_pos (mul_pos p.R_pos p.sin_q_pos) (sub_pos.mpr p.κ_lt_one))
    (D_C_pos fig p.hC p.hB)

theorem tip_ratio_eq_N : p.L / p.T.re = N fig p.C (p.g, p.q) := by
  have hcorr : D fig p.C (p.g, p.q) / D_C fig p.C (p.g, p.q) * p.T.re =
      p.R * sin p.q / (1 - p.κ) * D fig p.C (p.g, p.q) := by
    rw [p.T_re_eq_D_C, mul_left_comm, div_mul_cancel₀ _ (D_C_pos fig p.hC p.hB).ne']
  rw [N, div_eq_iff p.T_re_pos.ne', sub_mul, hcorr]
  linear_combination p.tip_gap

theorem tendsto_repeatedRun_ratio {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc (p.repeatedArg n) p.g) :
    Tendsto (fun n => (p.repeatedRun n (x n)).F / (p.repeatedRun n (x n)).X)
      atTop (𝓝 (N fig p.C (p.g, p.q))) := by
  obtain ⟨_, hX, hF⟩ := p.tendsto_repeatedRun hx
  rw [← p.tip_ratio_eq_N]
  exact hF.div hX p.T_re_pos.ne'

theorem eq_stationary_iff :
    p = stationary fig ↔ p.C = fig.C_star ∧ (p.g, p.q) = starAngles fig := by
  cases p
  simp only [stationary, RunTemplates.mk.injEq, starAngles, Prod.mk.injEq]

theorem tip_ratio_maximum :
    p.L / p.T.re ≤ fig.C_star ∧ (p.L / p.T.re = fig.C_star ↔ p = stationary fig) := by
  rw [p.tip_ratio_eq_N, p.eq_stationary_iff]
  exact N_maximum fig p.hC p.hB

theorem dist_tips_eq :
    dist (toPt (pointStar p.T)) (toPt p.T) = 2 * p.T.re := by
  rw [toPt.dist_map, dist_pointStar_self, abs_of_pos p.T_re_pos]

theorem dist_tips_pos : 0 < dist (toPt (pointStar p.T)) (toPt p.T) := by
  rw [p.dist_tips_eq]
  exact mul_pos two_pos p.T_re_pos

theorem tip_pair_ratio_eq_N :
    (p.L - (siteStar (p.T, p.L)).2) / dist (toPt (pointStar p.T)) (toPt p.T) =
      N fig p.C (p.g, p.q) := by
  rw [p.tip_label_sub, p.dist_tips_eq, mul_div_mul_left _ _ two_ne_zero, p.tip_ratio_eq_N]

theorem tip_pair_maximum :
    let d := dist (toPt (pointStar p.T)) (toPt p.T)
    let Δ := p.L - (siteStar (p.T, p.L)).2
    Δ ≤ fig.C_star * d ∧ (Δ = fig.C_star * d ↔ p = stationary fig) := by
  dsimp only
  rw [← div_le_iff₀ p.dist_tips_pos, ← div_eq_iff p.dist_tips_pos.ne',
    p.tip_pair_ratio_eq_N, ← p.tip_ratio_eq_N]
  exact p.tip_ratio_maximum

end DelaunayChains.LimitFigure.RunTemplates
