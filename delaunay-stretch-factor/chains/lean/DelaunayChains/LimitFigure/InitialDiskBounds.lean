import DelaunayChains.LimitFigure.FanEndpointBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem tFam_drop (fig : LimitFigureBounds) {C a b : ℝ} (hC : C ∈ boxI)
    (hab : a < b) (hI : Icc a b ⊆ J_anchor fig.H) :
    fig.tFam C a - fig.tFam C b ∈ Ioo (62 / 100 * (b - a)) (78 / 100 * (b - a)) := by
  have hd (x) (hx : x ∈ Icc a b) := ((fig.htFam_anchor C hC).1 x (hI hx)).2.2.2.mono hI
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fig.tFam C)
    (fun u => odeRHS C u (fig.tFam C u)) hab (HasDerivWithinAt.continuousOn hd)
    (fun u hu => (hd u (mem_Icc_of_Ioo hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  obtain ⟨_, _, hl, hr, _⟩ := fig.hstrip_t C hC x (hI (mem_Icc_of_Ioo hx))
  rw [he, lt_div_iff₀ (sub_pos.mpr hab)] at hl
  rw [he, div_lt_iff₀ (sub_pos.mpr hab)] at hr
  constructor <;> linarith only [hl, hr]

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem M_initial_coeff_pos :
    0 < sin fig.H - fig.H * ell (p.M.t (-fig.H)) / p.M.t (-fig.H) := by
  have ht : 8768 / 10000 < p.M.t (-fig.H) := (fig.htFam_anchor p.C p.hC).2.2.1
  have hp : 0 < p.M.t (-fig.H) := lt_trans (by norm_num) ht
  have hc : ell (p.M.t (-fig.H)) < 1 / 2 := by
    rw [ell, sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith only [ht]
  rw [sub_pos, div_lt_iff₀ hp]
  calc
    _ < 73909 / 100000 * (1 / 2) :=
      mul_lt_mul_of_pos fig.hH_bounds.2 hc fig.hH_root.1 (by norm_num)
    _ < 6736 / 10000 * (8768 / 10000) := by norm_num
    _ < _ := mul_lt_mul_of_pos (sin_H_bounds fig).1 ht (by norm_num) hp

theorem t_g_lt : fig.tFam p.C p.g < 595 / 1000 := by
  have h := tFam_drop fig p.hC (p.order.1.trans p.order.2) p.M_subset_anchor
  have hg := (abs_le.mp p.hB.1).1
  unfold g0_center at hg
  linarith only [h.1, hg, fig.hH_bounds.1, (fig.htFam_anchor p.C p.hC).2.2.2]

theorem arcsin_t_g_lt_q : arcsin (fig.tFam p.C p.g) < p.q := by
  have hq := q_mem_quadrant p.hB
  exact (arcsin_lt_iff_lt_sin' ⟨(neg_neg_of_pos pi_div_two_pos).trans hq.1, hq.2.le⟩).mpr
    (p.t_g_lt.trans (lt_trans (by norm_num) p.sin_q_bounds.1))

theorem t_j_gt : 631 / 1000 < p.U.t p.j := by
  have h := tFam_drop fig p.hC p.order.2 (p.U_subset_M.trans p.M_subset_anchor)
  have hg := (fig.hstrip_t p.C p.hC p.g (g_mem_anchor fig p.hB)).1
  change 631 / 1000 < fig.tFam p.C p.j
  linarith only [hg, h.1, p.U_span_bounds.1]

theorem w_lt_arcsin_t_j : p.w < arcsin (p.U.t p.j) := by
  have hw : p.w ∈ Ico (-(π / 2)) (π / 2) :=
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans p.switchAngle.1.le,
      p.switchAngle.2.1.trans (q_mem_quadrant p.hB).2⟩
  exact (lt_arcsin_iff_sin_lt' hw).mpr
    (p.sin_w_bounds.2.trans (lt_trans (by norm_num) p.t_j_gt))

theorem U_radius_initial : p.U.radius p.j = sin p.w / p.U.t p.j := by
  rw [PlanarRun.radius, p.U_initial.1]

theorem U_radius_initial_bounds : p.U.radius p.j ∈ Ioo (0 : ℝ) (47 / 1000) := by
  refine ⟨p.isRun_U.radius_pos (left_mem_Icc.mpr p.order.2.le), ?_⟩
  rw [p.U_radius_initial, div_lt_iff₀ (lt_trans (by norm_num) p.t_j_gt)]
  linarith only [p.sin_w_bounds.2, p.t_j_gt]

theorem ell_t_j_lt : ell (p.U.t p.j) < 776 / 1000 := by
  rw [ell, sqrt_lt' (by norm_num : (0 : ℝ) < 776 / 1000)]
  nlinarith only [p.t_j_gt]

theorem U_initial_coeff_gt :
    963 / 1000 < cos p.w - sin p.w * ell (p.U.t p.j) / p.U.t p.j := by
  rw [mul_div_right_comm, ← p.U_radius_initial]
  have hr := p.U_radius_initial_bounds
  have hd := mul_lt_mul_of_pos hr.2 p.ell_t_j_lt hr.1 (by norm_num)
  exact lt_trans (by norm_num) (sub_lt_sub p.cos_w_bounds.1 hd)

theorem oU_initial_im_lo : 374 / 1000 < (p.oU p.j).im := by
  rw [p.U_center_initial, Complex.real_smul, Complex.im_ofReal_mul, unitDir_im]
  exact lt_trans (by norm_num) (mul_lt_mul_of_pos p.U_initial_coeff_gt p.sin_u_bounds.1
    (by norm_num) (lt_trans (by norm_num) p.sin_u_bounds.1))

end RunTemplates

end

end DelaunayChains.LimitFigure
