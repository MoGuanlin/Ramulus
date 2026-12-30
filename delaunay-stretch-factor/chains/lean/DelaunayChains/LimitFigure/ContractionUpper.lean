import DelaunayChains.LimitFigure.FinalAbscissa

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

def controlCeiling (y : ℝ) : ℝ := 562 / 1000 + 66 / 100 * y

namespace controlCeiling

theorem hasDerivAt_neg (g x : ℝ) :
    HasDerivAt (fun s => -controlCeiling (g - s)) (66 / 100) x := by
  have hd := ((hasDerivAt_id' x).const_sub g).const_mul (66 / 100)
  exact (hd.const_add (562 / 1000)).neg.congr_deriv (by ring)

private def lowerA (z : ℝ) : ℝ := 159349 / 100000 * (1 - z ^ 2 / 2)
private def lowerB (z : ℝ) : ℝ := -(15935 / 10000 * (z - z ^ 3 / 6 + z ^ 5 / 120))

private theorem margin {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1151 / 10000)) :
    let t := controlCeiling y
    let z := 284 / 1000 + y
    (1 - t ^ 2) * (166 / 100 * (1 - lowerB z) - lowerA z * t) -
      198 / 100 * t * (lowerA z - t) < -(7 / 1000) := by
  have hu (n : ℕ) := pow_le_pow_left₀ hy.1 hy.2 n
  have hl (n : ℕ) := pow_nonneg hy.1 n
  dsimp only [controlCeiling, lowerA, lowerB]
  ring_nf
  linarith only [hy.2, hu 2, hu 3, hl 4, hl 5, hl 6, hl 7]

private theorem velocity_gt {C x t a b : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hQ : Q_poly C x t < 0) (ha : a < A_coef C x) (hb : b < B_coef C x)
    (hm : (1 - t ^ 2) * (166 / 100 * (1 - b) - a * t) -
      198 / 100 * t * (a - t) < -(7 / 1000)) :
    -(66 / 100) < odeRHS C x t := by
  have hc := (one_sub_sq_pos ht).le
  have h₁ := mul_nonneg (sub_nonneg.mpr ha.le) (mul_nonneg ht.1.le
    (add_nonneg hc (by norm_num : (0 : ℝ) ≤ 198 / 100)))
  have h₂ := mul_nonneg (sub_nonneg.mpr hb.le) hc
  rw [odeRHS, lt_div_iff_of_neg hQ]
  unfold Q_poly
  linarith only [hm, h₁, h₂]

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

private theorem coeff_lt {x z : ℝ} (hx : x ∈ J_anchor fig.H)
    (hz : z ∈ Ioc (0 : ℝ) 1) (hzx : -x ≤ z) :
    lowerA z < A_coef p.C x ∧ lowerB z < B_coef p.C x := by
  have hneg : 0 ≤ -x := neg_nonneg.mpr (hx.2.trans (by norm_num [g0_center]))
  have hzπ := hz.2.trans one_le_pi_div_two
  have hc := (one_sub_sq_div_two_lt_cos hz.1.ne').trans_le
    (cos_le_cos_of_nonneg_of_le_pi hneg (hz.2.trans (one_le_two.trans two_le_pi)) hzx)
  have hs := (sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans hneg) hzπ hzx).trans_lt
    (sin_lt_sub_cube_add_pow_five hz.1)
  rw [cos_neg] at hc
  rw [sin_neg] at hs
  exact p.coeff_lower (by linarith only [pow_le_one₀ hz.1.le hz.2 (n := 2)])
    ((neg_pos.mpr (anchor_angle_signs fig hx).2).trans hs) hc hs

theorem odeRHS_gt {x : ℝ} (hx : x ∈ Icc p.j p.g)
    (he : fig.tFam p.C x = controlCeiling (p.g - x)) :
    -(66 / 100) < odeRHS p.C x (fig.tFam p.C x) := by
  have hy : p.g - x ∈ Icc (0 : ℝ) (1151 / 10000) :=
    ⟨sub_nonneg.mpr hx.2, (sub_le_sub_left hx.1 _).trans p.U_span_lt.le⟩
  have hz : 284 / 1000 + (p.g - x) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have hg := (abs_le.mp p.hB.1).1
  unfold g0_center at hg
  have hx' := p.M_subset_anchor (p.U_subset_M hx)
  obtain ⟨ha, hb⟩ := coeff_lt p hx' hz (by linarith only [hg])
  obtain ⟨hl, hr, hQ, _⟩ := (fig.htFam_anchor p.C p.hC).1 x hx'
  refine velocity_gt ⟨hl, hr⟩ hQ ha hb ?_
  rw [he]
  exact margin hy

end controlCeiling

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_control_upper_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0)
    {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.t x < controlCeiling (p.g - x) := by
  have hsub : Icc x p.g ⊆ Icc p.j p.g := Icc_subset_Icc hx.1 le_rfl
  have hI := hsub.trans (p.U_subset_M.trans p.M_subset_anchor)
  have hd (s) (hs : s ∈ Icc x p.g) :=
    ((fig.htFam_anchor p.C p.hC).1 s (hI hs)).2.2.2.neg.mono hI
  have bound (s) (hs : s ∈ Ico x p.g)
      (he : -fig.tFam p.C s = -controlCeiling (p.g - s)) :
      -odeRHS p.C s (fig.tFam p.C s) < 66 / 100 :=
    neg_lt.mp (controlCeiling.odeRHS_gt p (hsub (mem_Icc_of_Ico hs)) (neg_injective he))
  change fig.tFam p.C x < _
  by_contra! he
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun s => -odeRHS p.C s (fig.tFam p.C s)) (HasDerivWithinAt.continuousOn hd)
    (fun s hs => (hd s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (B := fun s => -controlCeiling (p.g - s)) (B' := fun _ => 66 / 100)
    (neg_le_neg he) (controlCeiling.hasDerivAt_neg p.g) bound (right_mem_Icc.mpr hx.2)
  have hg : fig.tFam p.C p.g < controlCeiling (p.g - p.g) := by
    simpa [controlCeiling] using p.t_g_lt_of_D_g hD
  exact (neg_lt_neg hg).not_ge h

theorem U_integral_reciprocal_gt_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    1915 / 10000 < ∫ x in p.j..p.g, 1 / p.U.t x := by
  refine lt_of_lt_of_le ?_ (p.isRun_U.scalar.integral_reciprocal_lower p.order.2.le
    (b := 562 / 1000) (m := 66 / 100) (by norm_num : (0 : ℝ) < 60 / 100)
    (fun _ hx => (p.U_control_upper_of_D_g hD hx).le))
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < (60 / 100) ^ 2)]
  have h : 60001 / 100000 < 2 * (60 / 100) - 562 / 1000 - 66 / 100 / 2 * (p.g - p.j) := by
    linarith only [p.U_span_lt]
  exact lt_trans (by norm_num) (mul_lt_mul_of_pos' p.U_span_bounds.1 h
    (by norm_num) (sub_pos.mpr p.order.2))

theorem U_exp_upper_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    exp (-(∫ x in p.j..p.g, 1 / p.U.t x)) < 82584 / 100000 := by
  refine (exp_lt_exp.mpr (neg_lt_neg (p.U_integral_reciprocal_gt_of_D_g hD))).trans ?_
  rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (one_add_div_pow_le_exp (m := 128) (by norm_num)) (by norm_num))
  norm_num

theorem κ_upper_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    p.κ < 371 / 10000 := by
  rw [p.κ_eq_rho_mul_exp]
  exact (mul_lt_mul_of_pos p.rho_bounds_tight.2 (p.U_exp_upper_of_D_g hD)
    (fig.hstrip_rho _ p.hB).1 (by norm_num)).trans (by norm_num)

theorem stationary_κ_bounds (fig : LimitFigureBounds) :
    (stationary fig).κ ∈ Ioo (37 / 1000) (371 / 10000) :=
  ⟨(stationary fig).κ_lower_of_ode, (stationary fig).κ_upper_of_D_g (angularGradient_star fig).1⟩

end RunTemplates

end

end DelaunayChains.LimitFigure
