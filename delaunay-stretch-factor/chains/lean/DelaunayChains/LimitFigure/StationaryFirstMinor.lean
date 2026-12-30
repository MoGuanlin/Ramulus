import DelaunayChains.LimitFigure.InitialDiskBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem V0pp_fun_eq (C x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    V0pp_fun C x t = A_coef C x * t / ell t + (A_coef C x * t - 1) / ell t ^ 3 := by
  unfold V0pp_fun
  field_simp [(ell_pos ht).ne']
  rw [ell_sq ht]
  ring

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

private theorem level_bounds : p.C ∈ Ioo (159 / 100) (16 / 10) :=
  Icc_subset_Ioo (by norm_num [c0_center]) (by norm_num [c0_center]) p.hC

theorem t_g_bounds : fig.tFam p.C p.g ∈ Ioo (56 / 100) (595 / 1000) :=
  ⟨(fig.hstrip_t _ p.hC _ (g_mem_anchor fig p.hB)).1, p.t_g_lt⟩

theorem ell_t_g_bounds : ell (fig.tFam p.C p.g) ∈ Ioo (8 / 10) (83 / 100) := by
  obtain ⟨hl, hu⟩ := p.t_g_bounds
  constructor
  · apply lt_sqrt_of_sq_lt
    linarith only [pow_le_pow_left₀ (lt_trans (by norm_num) hl).le hu.le 2]
  · apply (sqrt_lt' (by norm_num : (0 : ℝ) < 83 / 100)).mpr
    linarith only [pow_le_pow_left₀ (by norm_num) hl.le 2]

theorem t_j_lt : fig.tFam p.C p.j < 7 / 10 := by
  have h := tFam_drop fig p.hC p.order.2 (p.U_subset_M.trans p.M_subset_anchor)
  linarith only [h.2, p.U_span_lt, p.t_g_lt]

private theorem t_j_mem : fig.tFam p.C p.j ∈ Ioo (0 : ℝ) 1 :=
  (matched_control fig p.hC (j_mem_anchor fig p.hB)).mem_Ioo

theorem ell_t_j_gt : 7 / 10 < ell (fig.tFam p.C p.j) := by
  apply lt_sqrt_of_sq_lt
  linarith only [pow_le_pow_left₀ p.t_j_mem.1.le p.t_j_lt.le 2]

theorem A_mul_t_g_gt : 84 / 100 < A_coef p.C p.g * fig.tFam p.C p.g := by
  have ha := mul_lt_mul_of_pos p.level_bounds.1 p.cos_g_gt (by norm_num)
    (lt_trans (by norm_num) p.cos_g_gt)
  exact lt_trans (by norm_num) (mul_lt_mul_of_pos ha p.t_g_bounds.1 (by norm_num)
    (lt_trans (by norm_num) p.t_g_bounds.1))

theorem B_coef_g_gt : -45 / 100 < B_coef p.C p.g := by
  have hs : -sin p.g < 281 / 1000 := by linarith only [p.sin_g_bounds.1]
  have hp : 0 < p.C := lt_trans (by norm_num) p.level_bounds.1
  unfold B_coef
  linarith only [mul_lt_mul_of_pos p.level_bounds.2 hs hp (by norm_num)]

theorem A_mul_t_j_lt : A_coef p.C p.j * fig.tFam p.C p.j < 112 / 100 := by
  have hp : 0 < p.C := lt_trans (by norm_num) p.level_bounds.1
  have ha := (mul_le_of_le_one_right hp.le (cos_le_one p.j)).trans_lt p.level_bounds.2
  exact (mul_lt_mul_of_pos' ha p.t_j_lt p.t_j_mem.1 (by norm_num)).trans_eq (by norm_num)

theorem neg_B_coef_lt (x : ℝ) : -B_coef p.C x < 16 / 10 := by
  have hp : 0 < p.C := lt_trans (by norm_num) p.level_bounds.1
  rw [B_coef, ← mul_neg]
  exact (mul_le_of_le_one_right hp.le (neg_le.mpr (neg_one_le_sin x))).trans_lt p.level_bounds.2

theorem V0pp_g_gt : 68 / 100 < V0pp_fun p.C p.g (fig.tFam p.C p.g) := by
  let t := fig.tFam p.C p.g
  have ht := (matched_control fig p.hC (g_mem_anchor fig p.hB)).mem_Ioo
  obtain ⟨hl, hu⟩ := p.ell_t_g_bounds
  have ha := p.A_mul_t_g_gt
  have h₁ : 1 < A_coef p.C p.g * t / ell t := by
    rw [one_lt_div (ell_pos ht)]
    exact hu.trans (lt_trans (by norm_num) ha)
  have h₃ : -32 / 100 < (A_coef p.C p.g * t - 1) / ell t ^ 3 := by
    rw [lt_div_iff₀ (pow_pos (ell_pos ht) _)]
    linarith only [ha, pow_le_pow_left₀ (by norm_num) hl.le 3]
  rw [V0pp_fun_eq _ _ ht]
  exact lt_of_eq_of_lt (by norm_num) (add_lt_add h₁ h₃)

theorem V0pp_j_lt : V0pp_fun p.C p.j (fig.tFam p.C p.j) < 2 := by
  let t := fig.tFam p.C p.j
  have ht := p.t_j_mem
  have hc := p.ell_t_j_gt
  have ha := p.A_mul_t_j_lt
  have h₁ : A_coef p.C p.j * t / ell t < 16 / 10 := by
    rw [div_lt_iff₀ (ell_pos ht)]
    linarith only [ha, hc]
  have h₃ : (A_coef p.C p.j * t - 1) / ell t ^ 3 < 4 / 10 := by
    rw [div_lt_iff₀ (pow_pos (ell_pos ht) _)]
    linarith only [ha, pow_le_pow_left₀ (by norm_num) hc.le 3]
  rw [V0pp_fun_eq _ _ ht]
  exact (add_lt_add h₁ h₃).trans_eq (by norm_num)

end RunTemplates

end

end DelaunayChains.LimitFigure
