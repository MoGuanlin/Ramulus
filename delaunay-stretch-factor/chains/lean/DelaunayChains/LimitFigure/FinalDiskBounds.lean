import DelaunayChains.LimitFigure.InitialDiskBounds
import DelaunayChains.LimitFigure.Placements

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

private theorem control_lt_of_velocity {C x t : ℝ}
    (ha : 1527 / 1000 < A_coef C x) (hb : -448 / 1000 < B_coef C x)
    (ht : t < 595 / 1000) (hQ : Q_poly C x t < 0) (hv : odeRHS C x t < -62 / 100) :
    t < 565 / 1000 := by
  rw [odeRHS, div_lt_iff_of_neg hQ] at hv
  unfold Q_poly at hv
  have h : 186 / 100 * (t * (A_coef C x - t)) <
      (1 - t ^ 2) * (162 / 100 * (1 - B_coef C x) - A_coef C x * t) := by
    linarith only [hv]
  by_contra! hl
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) hl
  have hprod : 565 / 1000 * (1527 / 1000 - 565 / 1000) ≤ t * (A_coef C x - t) := by
    have hm : 0 ≤ 1527 / 1000 - t - 565 / 1000 := by linarith only [ht]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) hm, mul_lt_mul_of_pos_right ha hp]
  have hc : 1 - t ^ 2 ≤ 681 / 1000 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hl 2]
  have hm : 162 / 100 * (1 - B_coef C x) - A_coef C x * t ≤ 1484 / 1000 := by
    linarith only [hb, mul_le_mul ha.le hl (by norm_num) (by linarith only [ha])]
  have hc' := one_sub_sq_pos (show t ∈ Ioo (0 : ℝ) 1 from ⟨hp, ht.trans (by norm_num)⟩)
  linarith only [h, hprod, mul_le_mul_of_nonneg hc hm hc'.le (by norm_num)]

theorem IsRun.integral_reciprocal_lower {C a g : ℝ} {s h X F : ℝ → ℝ}
    (R : IsRun C a g s h X F) (hag : a ≤ g) {b m d : ℝ} (hd : 0 < d)
    (hs : ∀ x ∈ Icc a g, s x ≤ b + m * (g - x)) :
    (g - a) * (2 * d - b - m / 2 * (g - a)) / d ^ 2 ≤ ∫ x in a..g, 1 / s x := by
  let P := fun x => ((2 * d - b) * (x - g) + m / 2 * (x - g) ^ 2) / d ^ 2
  let v := fun x => (2 * d - b - m * (g - x)) / d ^ 2
  have hP (x) : HasDerivAt P (v x) x := by
    have hx := (hasDerivAt_id' x).sub_const g
    refine (((hx.const_mul (2 * d - b)).add ((hx.pow 2).const_mul (m / 2))).div_const
      (d ^ 2)).congr_deriv ?_
    dsimp [v]
    ring
  have hc : ContinuousOn (fun x => 1 / s x) (Icc a g) :=
    continuousOn_const.div R.continuous fun x hx => (R.control x hx).mem_Ioo.1.ne'
  calc
    _ = P g - P a := by dsimp [P]; ring
    _ ≤ _ := by
      refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := v) hag
        (fun x _ => (hP x).continuousAt.continuousWithinAt)
        (fun x _ => (hP x).hasDerivWithinAt) hc.integrableOn_Icc ?_
      intro x hx
      have hx' := mem_Icc_of_Ioo hx
      have hp := (R.control x hx').mem_Ioo.1
      dsimp only [v]
      rw [div_le_div_iff₀ (sq_pos_of_pos hd) hp]
      linarith only [sq_nonneg (s x - d), mul_le_mul_of_nonneg_right (hs x hx') hp.le]

private theorem exp_neg_upper : exp (-(188 / 1000)) < 830 / 1000 := by
  let y : ℝ := 188 / 1000 / 16
  rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  calc
    1 < 830 / 1000 * (y + 1) ^ 16 := by norm_num [y]
    _ ≤ 830 / 1000 * exp y ^ 16 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num [y]) (add_one_le_exp y) _)
        (by norm_num)
    _ = _ := by rw [← exp_natCast_mul]; norm_num [y]

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem coeff_lower {x l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hc : l < cos x) (hs : -sin x < r) :
    159349 / 100000 * l < A_coef p.C x ∧ -(15935 / 10000 * r) < B_coef p.C x := by
  have hC : p.C ∈ Ioo (159349 / 100000) (15935 / 10000) :=
    Icc_subset_Ioo (by norm_num [c0_center]) (by norm_num [c0_center]) p.hC
  have hpos : 0 < p.C := lt_trans (by norm_num) hC.1
  refine ⟨mul_lt_mul_of_pos' hC.1 hc hl hpos, ?_⟩
  unfold B_coef
  linarith only [mul_lt_mul_of_pos hC.2 hs hpos hr]

theorem end_coeff_bounds_tight :
    15295 / 10000 < A_coef p.C p.g ∧ -4465 / 10000 < B_coef p.C p.g := by
  have hs : -sin p.g < 2802 / 10000 := by linarith only [p.sin_g_bounds_tight.1]
  obtain ⟨ha, hb⟩ := p.coeff_lower (by norm_num) (by norm_num) p.cos_g_gt_tight hs
  exact ⟨lt_trans (by norm_num) ha, lt_trans (by norm_num) hb⟩

theorem end_coeff_bounds :
    1527 / 1000 < A_coef p.C p.g ∧ -448 / 1000 < B_coef p.C p.g :=
  ⟨lt_trans (by norm_num) p.end_coeff_bounds_tight.1,
    lt_trans (by norm_num) p.end_coeff_bounds_tight.2⟩

theorem t_g_lt_of_ode : fig.tFam p.C p.g < 565 / 1000 := by
  obtain ⟨_, _, _, hv, hQ⟩ := fig.hstrip_t p.C p.hC p.g (g_mem_anchor fig p.hB)
  exact control_lt_of_velocity p.end_coeff_bounds.1 p.end_coeff_bounds.2 p.t_g_lt
    (hQ.trans (by norm_num)) hv

theorem ell_t_g_gt : 825 / 1000 < ell (fig.tFam p.C p.g) := by
  have ht := (fig.hstrip_t p.C p.hC p.g (g_mem_anchor fig p.hB)).1
  apply lt_sqrt_of_sq_lt
  linarith only [pow_le_pow_left₀ (lt_trans (by norm_num) ht).le p.t_g_lt_of_ode.le 2]

theorem incomingCoeff_lt : p.incomingCoeff < -197 / 1000 := by
  have ht : 0 < fig.tFam p.C p.g :=
    (p.isRun_U.control_mem (right_mem_Icc.mpr p.order.2.le)).1
  have h : 954 / 1000 < sin p.q * ell (fig.tFam p.C p.g) / fig.tFam p.C p.g := by
    rw [lt_div_iff₀ ht]
    have he := mul_lt_mul_of_pos' p.sin_q_bounds.1 p.ell_t_g_gt (by norm_num) p.sin_q_pos
    linarith only [he, p.t_g_lt_of_ode]
  exact (sub_lt_sub p.cos_q_lt h).trans_le (by norm_num)

theorem U_control_upper {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.t x < 565 / 1000 + 78 / 100 * (p.g - x) := by
  change fig.tFam p.C x < _
  rcases hx.2.eq_or_lt with rfl | hxg
  · simpa using p.t_g_lt_of_ode
  have hI := (Icc_subset_Icc hx.1 le_rfl).trans (p.U_subset_M.trans p.M_subset_anchor)
  linarith only [p.t_g_lt_of_ode, (tFam_drop fig p.hC hxg hI).2]

theorem U_integral_reciprocal_gt : 188 / 1000 < ∫ x in p.j..p.g, 1 / p.U.t x := by
  refine lt_of_lt_of_le ?_ (p.isRun_U.scalar.integral_reciprocal_lower p.order.2.le
    (by norm_num : (0 : ℝ) < 61 / 100) (fun _ hx => (p.U_control_upper hx).le))
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < (61 / 100) ^ 2)]
  have h : 61 / 100 < 2 * (61 / 100) - 565 / 1000 - 78 / 100 / 2 * (p.g - p.j) := by
    linarith only [p.U_span_lt]
  exact lt_trans (by norm_num) (mul_lt_mul_of_pos' p.U_span_bounds.1 h
    (by norm_num) (sub_pos.mpr p.order.2))

theorem U_height_upper : p.U.h p.g < sin p.w * (830 / 1000) := by
  rw [p.isRun_U.scalar.height_eq (right_mem_Icc.mpr p.order.2.le), runHeight, p.U_initial.1]
  exact mul_lt_mul_of_pos_left
    ((exp_lt_exp.mpr (neg_lt_neg p.U_integral_reciprocal_gt)).trans exp_neg_upper) p.sin_w_pos

theorem κ_upper : p.κ < 374 / 10000 := by
  rw [κ, div_lt_iff₀ p.sin_q_pos]
  calc
    _ < sin p.w * (830 / 1000) := p.U_height_upper
    _ < 294 / 10000 * (830 / 1000) := mul_lt_mul_of_pos_right p.sin_w_bounds.2 (by norm_num)
    _ < 374 / 10000 * (6535 / 10000) := by norm_num
    _ < _ := mul_lt_mul_of_pos_left p.sin_q_bounds.1 (by norm_num)

theorem oU_final_eq_S_one :
    p.oU p.g = p.S 1 (p.incomingCoeff • unitDir p.g) := by
  rw [oU, sub_eq_iff_eq_add'.mp p.U_center_end, map_add, starRingEnd_self_apply,
    p.S_one, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, mul_assoc,
    map_mul, Complex.conj_ofReal]

theorem oU_final_re :
    (p.oU p.g).re = p.τ.re - p.κ * (p.τ.re - p.incomingCoeff * cos p.g) := by
  rw [p.oU_final_eq_S_one, p.S_one_re, Complex.real_smul, Complex.re_ofReal_mul, unitDir_re]

theorem oU_final_im :
    (p.oU p.g).im = p.τ.im + p.κ * (p.τ.im + p.incomingCoeff * (-sin p.g)) := by
  rw [p.oU_final_eq_S_one, p.S_one_im, Complex.real_smul, Complex.im_ofReal_mul, unitDir_im]
  ring

theorem oU_final_im_hi (hτ : p.τ.im < 3644 / 10000) : (p.oU p.g).im < 376 / 1000 := by
  have hs : 28 / 100 < -sin p.g := by linarith only [p.sin_g_bounds.2]
  have hc : 197 / 1000 < -p.incomingCoeff := by linarith only [p.incomingCoeff_lt]
  have hu : p.τ.im + p.incomingCoeff * (-sin p.g) < 3093 / 10000 := by
    linarith only [hτ, mul_lt_mul_of_pos hc hs (by norm_num) (by linarith only [hs])]
  rw [p.oU_final_im]
  exact (add_lt_add hτ (mul_lt_mul_of_pos p.κ_upper hu p.κ_pos (by norm_num))).trans
    (by norm_num)

end RunTemplates

end

end DelaunayChains.LimitFigure
