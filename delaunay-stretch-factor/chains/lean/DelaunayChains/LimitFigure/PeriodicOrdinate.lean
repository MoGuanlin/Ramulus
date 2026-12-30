import DelaunayChains.LimitFigure.PeriodicAbscissa

namespace DelaunayChains.LimitFigure.RunTemplates

open Real Set
open scoped InnerProductSpace

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_cos_alpha_bounds {x : ℝ}
    (hα : p.U.alpha x ∈ Ioo (286 / 1000) (315 / 1000)) :
    cos (p.U.alpha x) ∈ Ioo (95 / 100) (96 / 100) := by
  have hm : AntitoneOn cos (Icc (286 / 1000) (315 / 1000)) :=
    antitoneOn_cos.mono (Icc_subset_Icc (by norm_num) (le_trans (by norm_num) two_le_pi))
  have hl : 95 / 100 < cos (315 / 1000) :=
    lt_of_lt_of_le (by norm_num) one_sub_sq_div_two_le_cos
  have hu : cos (286 / 1000) < 96 / 100 :=
    (cos_le_one_sub_sq_div_two_add_pow_four _).trans_lt (by norm_num)
  exact Icc_subset_Ioo hl hu (hm.mapsTo_Icc (Ioo_subset_Icc_self hα))

theorem AU_im_deriv {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    HasDerivWithinAt (fun u => (p.AU u).im) (p.U.v x * cos (p.U.alpha x)) (Icc p.j p.g) x := by
  have hd : HasDerivWithinAt (fun u => (p.AU u).im)
      (Complex.I * p.U.v x * unitDir (-p.U.alpha x)).im (Icc p.j p.g) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x (p.isRun_U.conj_short hx)
  exact hd.congr_deriv (by simp)

theorem AU_im_gain_bounds
    (hc : ∀ u ∈ Icc p.j p.g, cos (p.U.alpha u) ∈ Ioo (95 / 100) (96 / 100))
    {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    (p.AU x).im - p.Df.im ∈ Icc ((p.U.FA x - p.U.FA p.j) * (95 / 100))
      ((p.U.FA x - p.U.FA p.j) * (96 / 100)) := by
  rw [← p.U_initial.2.1]
  exact p.isRun_U.short_projection_bounds (X := fun u => (p.AU u).im)
    (w := fun u => cos (p.U.alpha u)) (fun _ hu => p.AU_im_deriv hu)
    (fun u hu => Ioo_subset_Icc_self (hc u hu)) hx

theorem AU_im_gain
    (hc : ∀ u ∈ Icc p.j p.g, cos (p.U.alpha u) ∈ Ioo (95 / 100) (96 / 100))
    (hF : p.U.FA p.g - p.U.FA p.j ∈ Ioo (1257 / 1000000) (1355 / 1000000)) :
    (p.AU p.g).im - p.Df.im ∈ Ioo (1194 / 1000000) (1301 / 1000000) := by
  obtain ⟨hl, hu⟩ := p.AU_im_gain_bounds hc (right_mem_Icc.mpr p.order.2.le)
  exact ⟨by linarith only [hl, hF.1], by linarith only [hu, hF.2]⟩

theorem E_im_sub_Df_im : p.E.im - p.Df.im = 2 * sin p.w * cos p.u := by
  simpa [-Complex.ofReal_sin] using congrArg Complex.im p.E_sub_Df

theorem E_im_sub_Df_im_bounds :
    p.E.im - p.Df.im ∈ Ioo (5409 / 100000) (5411 / 100000) := by
  obtain ⟨hw, hw'⟩ := p.sin_w_bounds_tight
  obtain ⟨hu, hu'⟩ := p.cos_u_bounds
  rw [p.E_im_sub_Df_im, mul_assoc]
  have hl := mul_lt_mul_of_pos' hw hu (by norm_num) p.sin_w_pos
  have hr := mul_lt_mul_of_pos hw' hu' p.sin_w_pos (by norm_num)
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

theorem τ_im_sub_Df_im :
    (1 + p.κ) * (p.τ.im - p.Df.im) =
      (p.AU p.g).im - p.Df.im + p.κ * (p.E.im - p.Df.im) := by
  have he : p.AU p.g = p.S 1 p.E := p.U_end.1
  rw [he, p.S_one_im]
  ring

theorem τ_im_lt_of_gain {a b : ℝ} (hκ : p.κ ∈ Ioo (37 / 1000) (371 / 10000))
    (hA : (p.AU p.g).im - p.Df.im < a) (hb : 361273 / 1000000 < b)
    (h : a + 371 / 10000 * (5411 / 100000) ≤
      (1 + 37 / 1000) * (b - 361273 / 1000000)) :
    p.τ.im < b := by
  have hd := mul_lt_mul_of_pos hκ.2 p.E_im_sub_Df_im_bounds.2 p.κ_pos (by norm_num)
  have hu : p.τ.im - p.Df.im < b - 361273 / 1000000 := by
    apply (mul_lt_mul_iff_right₀ (add_pos one_pos p.κ_pos)).mp
    rw [p.τ_im_sub_Df_im]
    exact ((add_lt_add hA hd).trans_le h).trans
      (mul_lt_mul_of_pos_right (add_lt_add_right hκ.1 _) (sub_pos.mpr hb))
  linarith only [hu, p.Df_bounds_tight.2.2]

theorem τ_im_bounds_of_gain (hκ : p.κ ∈ Ioo (37 / 1000) (371 / 10000))
    (hA : (p.AU p.g).im - p.Df.im ∈ Ioo (1194 / 1000000) (1301 / 1000000)) :
    p.τ.im ∈ Ioo (3643 / 10000) (36447 / 100000) := by
  have hd := mul_lt_mul_of_pos' hκ.1 p.E_im_sub_Df_im_bounds.1 (by norm_num) p.κ_pos
  have hl : 308 / 100000 < p.τ.im - p.Df.im := by
    apply (mul_lt_mul_iff_right₀ (add_pos one_pos p.κ_pos)).mp
    rw [p.τ_im_sub_Df_im]
    linarith only [hA.1, hκ.2, hd]
  exact ⟨by linarith only [hl, p.Df_bounds_tight.2.1],
    p.τ_im_lt_of_gain hκ hA.2 (by norm_num) (by norm_num)⟩

theorem tip_determinant (hx : p.τ.re < 9338 / 10000) (hy : 3643 / 10000 < p.τ.im) :
    23 / 10000 < ⟪Complex.I * p.Df, p.τ⟫_ℝ := by
  obtain ⟨hr, hi⟩ := p.Df_bounds_tight
  have hl := mul_lt_mul_of_pos' hr.1 hy (by norm_num) (lt_trans (by norm_num) hr.1)
  have hu := mul_lt_mul_of_pos hi.2 hx (lt_trans (by norm_num) hi.1) (by norm_num)
  rw [real_inner_comm, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_comm Complex.I, Complex.mul_I_re, Complex.mul_I_im]
  linarith only [hl, hu]

end DelaunayChains.LimitFigure.RunTemplates
