import DelaunayChains.LimitFigure.ControlBarrier
import DelaunayChains.LimitFigure.FanEndpointBounds

namespace DelaunayChains.LimitFigure.RunTemplates

open ODEModel Real Set

noncomputable section

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_control_lower {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    controlBarrier (x - p.j) < p.U.t x := by
  have hI := (Icc_subset_Icc hx.1 le_rfl).trans (p.U_subset_M.trans p.M_subset_anchor)
  have ht (s) (hs : s ∈ Icc x p.g) := (fig.htFam_anchor p.C p.hC).1 s (hI hs)
  have hd (s) (hs : s ∈ Icc x p.g) := (ht s hs).2.2.2.mono hI
  have hu : 3989 / 10000 < p.u ∧ p.u < 399 / 1000 := fig.hstrip_u _ p.hB
  have bound (s) (hs : s ∈ Ico x p.g)
      (he : fig.tFam p.C s = controlBarrier (s - p.j)) :
      odeRHS p.C s (fig.tFam p.C s) < -controlBarrier.rate (s - p.j) := by
    obtain ⟨hl, hr, hQ, _⟩ := ht s (mem_Icc_of_Ico hs)
    have hjs := hx.1.trans hs.1
    refine controlBarrier.odeRHS_lt p.hC ⟨sub_nonneg.mpr hjs, ?_⟩ ?_ ?_ ⟨hl, hr⟩ hQ he
    · linarith only [hs.2, p.U_span_lt]
    · linarith only [hu.1, p.neg_j]
    · linarith only [hu.2, p.neg_j, hjs]
  change controlBarrier (x - p.j) < fig.tFam p.C x
  by_contra! he
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun s => odeRHS p.C s (fig.tFam p.C s)) (HasDerivWithinAt.continuousOn hd)
    (fun s hs => (hd s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (B := fun s => controlBarrier (s - p.j)) (B' := fun s => -controlBarrier.rate (s - p.j))
    he (controlBarrier.hasDerivAt_sub p.j) bound (right_mem_Icc.mpr hx.2)
  have hg := (fig.hstrip_t p.C p.hC p.g (g_mem_anchor fig p.hB)).1
  exact ((controlBarrier.end_lt p.U_span_bounds).trans hg).not_ge h

theorem t_j_gt_of_ode : 634 / 1000 < p.U.t p.j := by
  simpa [controlBarrier] using p.U_control_lower (left_mem_Icc.mpr p.order.2.le)

theorem ell_t_j_lt_of_ode : ell (p.U.t p.j) < 7734 / 10000 := by
  rw [ell, sqrt_lt' (by norm_num : (0 : ℝ) < 7734 / 10000)]
  nlinarith only [p.t_j_gt_of_ode]

theorem U_initial_coeff_lower :
    9637 / 10000 < cos p.w - sin p.w * ell (p.U.t p.j) / p.U.t p.j := by
  have hc : sin p.w * ell (p.U.t p.j) / p.U.t p.j < 35867 / 1000000 := by
    rw [div_lt_iff₀ (lt_trans (by norm_num) p.t_j_gt_of_ode)]
    calc
      _ < 294 / 10000 * (7734 / 10000) :=
        mul_lt_mul_of_pos p.sin_w_bounds.2 p.ell_t_j_lt_of_ode p.sin_w_pos (by norm_num)
      _ < 35867 / 1000000 * (634 / 1000) := by norm_num
      _ < _ := mul_lt_mul_of_pos_left p.t_j_gt_of_ode (by norm_num)
  exact lt_of_le_of_lt (by norm_num) (sub_lt_sub p.cos_w_gt hc)

theorem oU_initial_re_lo : 888 / 1000 < (p.oU p.j).re := by
  rw [p.U_center_initial, Complex.real_smul, Complex.re_ofReal_mul, unitDir_re]
  exact lt_trans (by norm_num) (mul_lt_mul_of_pos p.U_initial_coeff_lower p.cos_u_bounds.1
    (by norm_num) (lt_trans (by norm_num) p.cos_u_bounds.1))

end

end DelaunayChains.LimitFigure.RunTemplates
