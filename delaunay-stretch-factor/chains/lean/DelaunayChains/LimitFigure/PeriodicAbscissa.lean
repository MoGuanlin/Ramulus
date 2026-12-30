import DelaunayChains.LimitFigure.FanEndpointBounds
import DelaunayChains.LimitFigure.Placements

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

private theorem sin_increment_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 714 / 1000) :
    66 / 100 * (b - a) ≤ sin b - sin a := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv continuous_sin.continuousOn
    differentiable_sin.differentiableOn ?_ a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  intro x hx
  have h := interior_subset hx
  rw [Real.deriv_sin]
  refine le_trans ?_ one_sub_sq_div_two_le_cos
  linarith only [pow_le_pow_left₀ (ha.trans h.1) (h.2.trans hb) 2]

theorem IsPlanarRun.short_projection_bounds {C a g x l r : ℝ} {R : PlanarRun}
    (S : IsPlanarRun C a g R) {X w : ℝ → ℝ}
    (hd : ∀ u ∈ Icc a g, HasDerivWithinAt X (R.v u * w u) (Icc a g) u)
    (hw : ∀ u ∈ Icc a g, w u ∈ Icc l r) (hx : x ∈ Icc a g) :
    X x - X a ∈ Icc ((R.FA x - R.FA a) * l) ((R.FA x - R.FA a) * r) := by
  have hf (b u : ℝ) (hu : u ∈ Icc a g) := (S.short_label hu).mul_const b
  have hv (u) (hu : u ∈ Icc a g) := (S.speeds hu).1.le
  rw [sub_mul, sub_mul]
  exact ⟨increment_le_of_deriv_le (hf l) hd
      (fun u hu => mul_le_mul_of_nonneg_left (hw u hu).1 (hv u hu)) hx,
    increment_le_of_deriv_le hd (hf r)
      (fun u hu => mul_le_mul_of_nonneg_left (hw u hu).2 (hv u hu)) hx⟩

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_alpha_bounds {x : ℝ} (hx : x ∈ Icc p.j p.g)
    (hl : 634 / 1000 - 66 / 100 * (x - p.j) < p.U.t x)
    (hu : p.U.t x < 562 / 1000 + 66 / 100 * (p.g - x)) :
    p.U.alpha x ∈ Ioo (286 / 1000) (315 / 1000) := by
  have hj : -p.j < 399 / 1000 := p.neg_j.trans_lt (fig.hstrip_u _ p.hB).2
  have hg : p.g < -(2838 / 10000) := (g_mem_anchor fig p.hB).2.trans_lt (by norm_num [g0_center])
  have ha : 0 < 286 / 1000 - x := by linarith only [hx.2, hg]
  have hb : 315 / 1000 - x ≤ 714 / 1000 := by linarith only [hx.1, hj]
  have hπ : 315 / 1000 - x < π / 2 := hb.trans_lt (lt_of_lt_of_le (by norm_num) one_le_pi_div_two)
  unfold PlanarRun.alpha
  constructor
  · have hs : sin (685 / 1000) < 634 / 1000 :=
      (sin_le_sub_cube_add_pow_five (by norm_num)).trans_lt (by norm_num)
    have hi := sin_increment_lower ha.le (b := 685 / 1000)
      (by linarith only [hx.1, hj]) (by norm_num)
    have ht : 286 / 1000 - x < arcsin (p.U.t x) := by
      apply (lt_arcsin_iff_sin_lt' ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans ha.le,
        by linarith only [hπ]⟩).mpr
      linarith only [hi, hs, hj, hl]
    linarith only [ht]
  · have hs : 562 / 1000 < sin (5988 / 10000) :=
      lt_of_lt_of_le (by norm_num) (sin_ge_sub_cube (by norm_num))
    have hi := sin_increment_lower (a := 5988 / 10000) (by norm_num)
      (by linarith only [hx.2, hg]) hb
    have ht : arcsin (p.U.t x) < 315 / 1000 - x := by
      apply (arcsin_lt_iff_lt_sin' ⟨by linarith only [ha, pi_div_two_pos], hπ.le⟩).mpr
      linarith only [hi, hs, hg, hu]
    linarith only [ht]

theorem U_sin_alpha_bounds {x : ℝ}
    (hα : p.U.alpha x ∈ Ioo (286 / 1000) (315 / 1000)) :
    sin (p.U.alpha x) ∈ Ioo (282 / 1000) (31 / 100) := by
  have hm : MonotoneOn sin (Icc (286 / 1000) (315 / 1000)) :=
    monotoneOn_sin.mono (Icc_subset_Icc (by linarith only [pi_div_two_pos])
      (le_trans (by norm_num) one_le_pi_div_two))
  have hl : 282 / 1000 < sin (286 / 1000) :=
    lt_of_lt_of_le (by norm_num) (sin_ge_sub_cube (by norm_num))
  have hu : sin (315 / 1000) < 31 / 100 :=
    (sin_le_sub_cube_add_pow_five (by norm_num)).trans_lt (by norm_num)
  exact Icc_subset_Ioo hl hu (hm.mapsTo_Icc (Ioo_subset_Icc_self hα))

theorem AU_re_gain_bounds
    (hs : ∀ u ∈ Icc p.j p.g, sin (p.U.alpha u) ∈ Ioo (282 / 1000) (31 / 100))
    {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    (p.AU x).re - p.Df.re ∈ Icc ((p.U.FA x - p.U.FA p.j) * (282 / 1000))
      ((p.U.FA x - p.U.FA p.j) * (31 / 100)) := by
  rw [← p.U_initial.2.1]
  exact p.isRun_U.short_projection_bounds (X := fun u => (p.AU u).re)
    (w := fun u => sin (p.U.alpha u)) (fun u hu => (p.isRun_U.scalar.flow u hu).horizontal)
    (fun u hu => Ioo_subset_Icc_self (hs u hu)) hx

theorem AU_re_gain
    (hs : ∀ u ∈ Icc p.j p.g, sin (p.U.alpha u) ∈ Ioo (282 / 1000) (31 / 100))
    (hF : p.U.FA p.g - p.U.FA p.j ∈ Ioo (1257 / 1000000) (1355 / 1000000)) :
    (p.AU p.g).re - p.Df.re ∈ Ioo (354 / 1000000) (421 / 1000000) := by
  obtain ⟨hl, hu⟩ := p.AU_re_gain_bounds hs (right_mem_Icc.mpr p.order.2.le)
  exact ⟨by linarith only [hl, hF.1], by linarith only [hu, hF.2]⟩

theorem Df_re_sub_E_re_bounds :
    p.Df.re - p.E.re ∈ Ioo (228 / 10000) (2281 / 100000) := by
  obtain ⟨hw, hw'⟩ := p.sin_w_bounds_tight
  obtain ⟨hu, hu'⟩ := p.sin_u_bounds
  rw [p.Df_re_sub_E_re, mul_assoc]
  have hl := mul_lt_mul_of_pos' hw hu (by norm_num) p.sin_w_pos
  have hr := mul_lt_mul_of_pos hw' hu' p.sin_w_pos (by norm_num)
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

theorem τ_re_sub_Df_re :
    (1 - p.κ) * (p.τ.re - p.Df.re) =
      (p.AU p.g).re - p.Df.re + p.κ * (p.Df.re - p.E.re) := by
  have he : p.AU p.g = p.S 1 p.E := p.U_end.1
  rw [he, p.S_one_re]
  ring

theorem τ_re_bounds (hκ : p.κ ∈ Ioo (37 / 1000) (371 / 10000))
    (hA : (p.AU p.g).re - p.Df.re ∈ Ioo (354 / 1000000) (421 / 1000000)) :
    p.τ.re ∈ Ioo (9337 / 10000) (9338 / 10000) := by
  obtain ⟨hl, hu⟩ := p.Df_re_sub_E_re_bounds
  have hp := sub_pos.mpr p.κ_lt_one
  have h₁ : 124 / 100000 < p.τ.re - p.Df.re := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [p.τ_re_sub_Df_re]
    linarith only [hA.1, hκ.1, mul_lt_mul_of_pos' hκ.1 hl (by norm_num) p.κ_pos]
  have h₂ : p.τ.re - p.Df.re < 133 / 100000 := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [p.τ_re_sub_Df_re]
    linarith only [hA.2, hκ.2, mul_lt_mul_of_pos hκ.2 hu p.κ_pos (by norm_num)]
  exact ⟨by linarith only [h₁, p.Df_bounds_tight.1.1], by linarith only [h₂, p.Df_bounds_tight.1.2]⟩

end RunTemplates

end DelaunayChains.LimitFigure
