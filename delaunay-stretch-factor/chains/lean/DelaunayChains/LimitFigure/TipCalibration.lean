import DelaunayChains.LimitFigure.RepeatedRuns

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem IsRun.matched_potential {C a g x : ℝ} {t h X F : ℝ → ℝ} {J : Set ℝ}
    (S : IsRun C a g t h X F) (ht : IsRegularProfile C J t) (hI : Icc a g ⊆ J)
    (hx : x ∈ Icc a g) :
    runPotential C t x (h x) (X x) (F x) = runPotential C t a (h a) (X a) (F a) := by
  have hd (y : ℝ) (hy : y ∈ Icc a g) :=
    hasDerivWithinAt_runPotential_matched ht hI hy (S.flow y hy)
  exact constant_of_has_deriv_right_zero (fun y hy => (hd y hy).continuousWithinAt)
    (fun y hy => (hd y (mem_Icc_of_Ico hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy)) x hx

theorem dist_pointStar_self (z : ℂ) : dist (pointStar z) z = 2 * |z.re| := by
  rw [Complex.dist_of_im_eq (pointStar_im z), pointStar_re, dist_comm, Real.dist_eq,
    sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos]

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

abbrev Z : ℝ → ℝ := Z_of p.C (fig.tFam p.C) (fun _ => 0)
abbrev W : ℝ → ℝ := W_of p.C (fig.tFam p.C) (fun _ => 0)

theorem W_j : p.W p.j = p.Z p.j + 2 - 2 * p.C * sin p.u := by
  unfold W Z W_of Z_of B_coef
  rw [← p.neg_j, sin_neg]
  ring

theorem M_potential {x : ℝ} (hx : x ∈ Icc (-fig.H) p.g) :
    runPotential p.C (fig.tFam p.C) x (p.M.h x) (p.M.A x).re (p.M.FA x) = 0 := by
  calc
    _ = runPotential p.C (fig.tFam p.C) (-fig.H)
        (p.M.h (-fig.H)) (p.M.A (-fig.H)).re (p.M.FA (-fig.H)) :=
      p.isRun_M.scalar.matched_potential (fig.htFam_anchor _ p.hC).1 p.M_subset_anchor hx
    _ = 0 := by
      obtain ⟨hh, hA, hF⟩ := p.M_initial
      rw [hh, hA, hF, P_re, runPotential_initial fig p.hC]

theorem U_potential {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    runPotential p.C (fig.tFam p.C) x (p.U.h x) (p.AU x).re (p.U.FA x) =
      sin p.w * p.W p.j - p.C * p.E.re := by
  calc
    _ = runPotential p.C (fig.tFam p.C) p.j (p.U.h p.j) (p.AU p.j).re (p.U.FA p.j) :=
      p.isRun_U.scalar.matched_potential (fig.htFam_anchor _ p.hC).1
        (p.U_subset_M.trans p.M_subset_anchor) hx
    _ = _ := by
      obtain ⟨hh, hA, hF⟩ := p.U_initial
      rw [hh, hA, hF, runPotential, p.W_j]
      change 2 * sin p.w - p.C * p.Df.re + sin p.w * p.Z p.j = _
      linear_combination -p.C * p.Df_re_sub_E_re

theorem M_endpoint : p.F0 - p.C * (p.M.A p.g).re = -p.M.h p.g * p.Z p.g := by
  have h := p.M_potential (right_mem_Icc.mpr (p.order.1.trans p.order.2).le)
  change p.F0 - p.C * (p.M.A p.g).re + p.M.h p.g * p.Z p.g = 0 at h
  linear_combination h

theorem U_endpoint :
    p.f - p.C * ((p.AU p.g).re - p.E.re) = sin p.w * p.W p.j - p.U.h p.g * p.Z p.g := by
  have h := p.U_potential (right_mem_Icc.mpr p.order.2.le)
  change p.f - p.C * (p.AU p.g).re + p.U.h p.g * p.Z p.g = _ at h
  linear_combination h

theorem T_re :
    p.T.re = (p.M.A p.g).re + p.R * ((p.AU p.g).re - p.E.re) / (1 - p.κ) := by
  simp only [T, O, τ, d, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
  field_simp [(sub_pos.mpr p.κ_lt_one).ne']
  ring

theorem tip_gap :
    p.L - p.C * p.T.re = -(p.R * sin p.q) / (1 - p.κ) * D fig p.C (p.g, p.q) := by
  calc
    _ = (p.F0 - p.C * (p.M.A p.g).re) +
        p.R * (p.f - p.C * ((p.AU p.g).re - p.E.re)) / (1 - p.κ) := by
      rw [L, Linf, p.T_re]
      ring
    _ = _ := by
      have hD : D fig p.C (p.g, p.q) = p.Z p.g - sin p.w / sin p.q * p.W p.j := rfl
      rw [p.M_endpoint, p.U_endpoint, ← p.R_mul_sin, ← p.κ_mul_sin, hD]
      field_simp [p.sin_q_pos.ne', (sub_pos.mpr p.κ_lt_one).ne']
      ring

theorem calibration_iff : p.L = p.C * p.T.re ↔ D fig p.C (p.g, p.q) = 0 := by
  have hn := div_ne_zero (neg_ne_zero.mpr (mul_pos p.R_pos p.sin_q_pos).ne')
    (sub_pos.mpr p.κ_lt_one).ne'
  rw [← sub_eq_zero, p.tip_gap, mul_eq_zero, or_iff_right hn]

theorem tip_label_sub : p.L - (siteStar (p.T, p.L)).2 = 2 * p.L := by
  change p.L - -p.L = _
  rw [sub_neg_eq_add, two_mul]

variable (fig : LimitFigureBounds)

theorem stationary_T_re_pos : 0 < (stationary fig).T.re := by
  rw [← (stationary_limits fig).1]
  exact (Arm.stationary fig).Xlim_pos

theorem stationary_calibration :
    (stationary fig).L = fig.C_star * (stationary fig).T.re :=
  (stationary fig).calibration_iff.mpr (D_star fig)

theorem stationary_L_pos : 0 < (stationary fig).L := by
  rw [stationary_calibration]
  exact mul_pos (C_star_pos fig) (stationary_T_re_pos fig)

theorem dist_tips :
    dist (toPt (pointStar (stationary fig).T)) (toPt (stationary fig).T) =
      2 * (stationary fig).T.re := by
  rw [toPt.dist_map, dist_pointStar_self, abs_of_pos (stationary_T_re_pos fig)]

theorem tips_ne : toPt (pointStar (stationary fig).T) ≠ toPt (stationary fig).T := by
  rw [← dist_pos, dist_tips]
  exact mul_pos two_pos (stationary_T_re_pos fig)

theorem stationary_tip_ratio :
    let p := stationary fig
    (p.L - (siteStar (p.T, p.L)).2) / dist (toPt (pointStar p.T)) (toPt p.T) = fig.C_star := by
  dsimp only
  rw [tip_label_sub, dist_tips, stationary_calibration,
    div_eq_iff (mul_pos two_pos (stationary_T_re_pos fig)).ne', mul_left_comm]

end RunTemplates

end

end DelaunayChains.LimitFigure
