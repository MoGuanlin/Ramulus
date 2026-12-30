import DelaunayChains.LimitFigure.InitialAbscissa
import DelaunayChains.LimitFigure.Placements

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem IsRun.integral_reciprocal_upper {C a g x b m : ℝ} {s h X F : ℝ → ℝ}
    (R : IsRun C a g s h X F) (hx : x ∈ Icc a g)
    (hs : ∀ u ∈ Icc a x, 1 / s u ≤ b + m * (u - a)) :
    (∫ u in a..x, 1 / s u) ≤ b * (x - a) + m / 2 * (x - a) ^ 2 := by
  let P := fun u => b * (u - a) + m / 2 * (u - a) ^ 2
  let v := fun u => b + m * (u - a)
  have hP (u) : HasDerivAt P (v u) u := by
    have hu := (hasDerivAt_id' u).sub_const a
    refine ((hu.const_mul b).add ((hu.pow 2).const_mul (m / 2))).congr_deriv ?_
    dsimp only [v]
    ring
  have hc : ContinuousOn (fun u => 1 / s u) (Icc a g) :=
    continuousOn_const.div R.continuous fun u hu => (R.control u hu).mem_Ioo.1.ne'
  have hI : Icc a x ⊆ Icc a g := Icc_subset_Icc le_rfl hx.2
  calc
    _ ≤ P x - P a := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := v)
      hx.1 (fun u _ => (hP u).continuousAt.continuousWithinAt)
      (fun u _ => (hP u).hasDerivWithinAt) (hc.mono hI).integrableOn_Icc
      (fun u hu => hs u (mem_Icc_of_Ioo hu))
    _ = _ := by simp [P]

theorem controlBarrier.one_lt_mul {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1151 / 10000)) :
    1 < (15773 / 10000 + 1827 / 1000 * y) * controlBarrier y := by
  have hs : y ^ 2 ≤ 1151 / 10000 * y := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hy.2 hy.1
  unfold controlBarrier
  linarith only [hs, hy.1, pow_nonneg hy.1 3]

private theorem exp_neg_lower : 82382 / 100000 < exp (-(19365 / 100000)) := by
  refine lt_of_lt_of_le ?_ (one_sub_div_pow_le_exp_neg (n := 128) (by norm_num))
  norm_num

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem rho_bounds_tight :
    rho_ratio fig.wfun p.q ∈ Ioo (44913 / 1000000) (44919 / 1000000) := by
  change sin p.w / sin p.q ∈ _
  rw [mem_Ioo, lt_div_iff₀ p.sin_q_pos, div_lt_iff₀ p.sin_q_pos]
  constructor
  · linarith only [p.sin_q_bounds_tight.2, p.sin_w_bounds_tight.1]
  · linarith only [p.sin_q_bounds_tight.1, p.sin_w_bounds_tight.2]

theorem U_elapsed {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    x - p.j ∈ Ico (0 : ℝ) (1151 / 10000) :=
  ⟨sub_nonneg.mpr hx.1, (sub_le_sub hx.2 le_rfl).trans_lt p.U_span_lt⟩

theorem U_reciprocal_lt {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    1 / p.U.t x < 15773 / 10000 + 1827 / 1000 * (x - p.j) := by
  have hy := p.U_elapsed hx
  have hp : 0 < 15773 / 10000 + 1827 / 1000 * (x - p.j) :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) hy.1)
  rw [div_lt_iff₀ (p.isRun_U.control_mem hx).1]
  exact (controlBarrier.one_lt_mul (mem_Icc_of_Ico hy)).trans
    (mul_lt_mul_of_pos_left (p.U_control_lower hx) hp)

theorem U_integral_reciprocal_upper {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    (∫ u in p.j..x, 1 / p.U.t u) ≤
      15773 / 10000 * (x - p.j) + 1827 / 1000 / 2 * (x - p.j) ^ 2 :=
  p.isRun_U.scalar.integral_reciprocal_upper hx fun _ hu =>
    (p.U_reciprocal_lt (Icc_subset_Icc le_rfl hx.2 hu)).le

theorem U_integral_reciprocal_lt_of_ode {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    (∫ u in p.j..x, 1 / p.U.t u) < 19365 / 100000 := by
  have hy := p.U_elapsed hx
  refine (p.U_integral_reciprocal_upper hx).trans_lt ?_
  linarith only [hy.2, pow_le_pow_left₀ hy.1 hy.2.le 2]

theorem U_exp_lower {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    82382 / 100000 < exp (-(∫ u in p.j..x, 1 / p.U.t u)) :=
  exp_neg_lower.trans (exp_lt_exp.mpr (neg_lt_neg (p.U_integral_reciprocal_lt_of_ode hx)))

theorem U_height_lower_of_ode {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    sin p.w * (82382 / 100000) < p.U.h x := by
  rw [p.isRun_U.scalar.height_eq hx, runHeight, p.U_initial.1]
  exact mul_lt_mul_of_pos_left (p.U_exp_lower hx) p.sin_w_pos

theorem κ_eq_rho_mul_exp :
    p.κ = rho_ratio fig.wfun p.q * exp (-(∫ u in p.j..p.g, 1 / p.U.t u)) := by
  apply (mul_right_cancel₀ p.sin_q_pos.ne')
  rw [p.κ_mul_sin, p.isRun_U.scalar.height_eq (right_mem_Icc.mpr p.order.2.le),
    runHeight, p.U_initial.1, mul_right_comm (rho_ratio _ _), rho_ratio,
    div_mul_cancel₀ _ p.sin_q_pos.ne']
  rfl

theorem κ_lower_of_ode : 37 / 1000 < p.κ := by
  rw [p.κ_eq_rho_mul_exp]
  exact lt_trans (by norm_num) (mul_lt_mul_of_pos p.rho_bounds_tight.1
    (p.U_exp_lower (right_mem_Icc.mpr p.order.2.le)) (by norm_num) (exp_pos _))

end RunTemplates

end

end DelaunayChains.LimitFigure
