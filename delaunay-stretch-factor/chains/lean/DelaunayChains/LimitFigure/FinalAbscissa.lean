import DelaunayChains.LimitFigure.AngularSensitivity
import DelaunayChains.LimitFigure.ContractionLower
import DelaunayChains.LimitFigure.FinalDiskBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem strictMonoOn_neg_k_s_control {C : ℝ} (hC : C ∈ boxI) (x : ℝ) :
    StrictMonoOn (fun s => -k_s x s C) {s ∈ Ioo (0 : ℝ) 1 | Q_poly C x s < 0} := by
  refine strictMonoOn_of_deriv_pos ((convexOn_Q hC x).convex_lt 0)
    (fun s hs => (hasDerivAt_k_s hs.1 x C).neg.continuousAt.continuousWithinAt) ?_
  intro s hs
  have h := interior_subset hs
  have hd : HasDerivAt (fun u => -k_s x u C) (-k_ss x s C) s := (hasDerivAt_k_s h.1 x C).neg
  rw [hd.deriv, k_ss]
  exact neg_pos.mpr (div_neg_of_neg_of_pos h.2 (pow_pos (ell_pos h.1) _))

theorem neg_k_s_eq_div {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (x C : ℝ) :
    -k_s x s C =
      (A_coef C x - s + B_coef C x * s * (1 - s ^ 2)) / ell s ^ 3 - A_coef C x := by
  rw [k_s, ← ell_sq hs]
  field_simp [(ell_pos hs).ne']
  ring

private theorem lt_anchorZVelocity (fig : LimitFigureBounds) {C x s d r : ℝ}
    (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hQ : Q_poly C x s < 0) (ht : s ≤ fig.tFam C x) (hd : ell s < d)
    (hr : 0 < r + A_coef C x)
    (hn : (r + A_coef C x) * d ^ 3 < A_coef C x - s + B_coef C x * s * (1 - s ^ 2)) :
    r < anchorZVelocity fig C x := by
  obtain ⟨hl, hu, hQt, _⟩ := (fig.htFam_anchor C hC).1 x hx
  rw [anchorZVelocity_eq_neg_k_s fig hC hx]
  refine lt_of_lt_of_le ?_ ((strictMonoOn_neg_k_s_control hC x).monotoneOn
    ⟨hs, hQ⟩ ⟨⟨hl, hu⟩, hQt⟩ ht)
  rw [neg_k_s_eq_div hs, lt_sub_iff_add_lt, lt_div_iff₀ (pow_pos (ell_pos hs) _)]
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hd (ell_pos hs).le (by decide)) hr).trans hn

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem j_coeff_bounds :
    1468 / 1000 < A_coef p.C p.j ∧ -620 / 1000 < B_coef p.C p.j := by
  have hc : 921449 / 1000000 < cos p.j := by
    rw [← cos_neg p.j, p.neg_j]
    exact p.cos_u_bounds.1
  have hs : -sin p.j < 3885 / 10000 := by
    rw [← sin_neg, p.neg_j]
    exact p.sin_u_bounds.2
  obtain ⟨ha, hb⟩ := p.coeff_lower (by norm_num) (by norm_num) hc hs
  exact ⟨lt_trans (by norm_num) ha, lt_trans (by norm_num) hb⟩

theorem anchorWVelocity_j_gt : 2762 / 1000 < anchorWVelocity fig p.C p.j := by
  obtain ⟨ha, hb⟩ := p.j_coeff_bounds
  have hd : ell (634 / 1000) < 77334 / 100000 := by
    rw [ell, sqrt_lt' (by norm_num : (0 : ℝ) < 77334 / 100000)]
    norm_num
  have hz : -174 / 1000 < anchorZVelocity fig p.C p.j := by
    refine lt_anchorZVelocity fig p.hC (j_mem_anchor fig p.hB) (by norm_num)
      ?_ p.t_j_gt_of_ode.le hd ?_ ?_
    · unfold Q_poly
      linarith only [ha, hb]
    · linarith only [ha]
    · linarith only [ha, hb]
  rw [anchorWVelocity, mul_assoc, ← A_coef]
  linarith only [hz, ha]

theorem anchorZVelocity_g_gt (ht : 562 / 1000 ≤ fig.tFam p.C p.g) :
    -1233 / 10000 < anchorZVelocity fig p.C p.g := by
  obtain ⟨ha, hb⟩ := p.end_coeff_bounds_tight
  have hd : ell (562 / 1000) < 82714 / 100000 := by
    rw [ell, sqrt_lt' (by norm_num : (0 : ℝ) < 82714 / 100000)]
    norm_num
  refine lt_anchorZVelocity fig p.hC (g_mem_anchor fig p.hB) (by norm_num) ?_ ht hd ?_ ?_
  · unfold Q_poly
    linarith only [ha, hb]
  · linarith only [ha]
  · linarith only [ha, hb]

theorem D_g_gt_of_le_t_g (ht : 562 / 1000 ≤ fig.tFam p.C p.g) :
    7 / 10000 < D_g fig p.C (p.g, p.q) := by
  have hw := mul_lt_mul_of_pos' p.rho_bounds_tight.1 p.anchorWVelocity_j_gt
    (by norm_num) (fig.hstrip_rho _ p.hB).1
  exact lt_trans (by norm_num) (add_lt_add (p.anchorZVelocity_g_gt ht) hw)

theorem t_g_lt_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    fig.tFam p.C p.g < 562 / 1000 := by
  by_contra! ht
  linarith only [hD, p.D_g_gt_of_le_t_g ht]

theorem ell_t_g_gt_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    8271 / 10000 < ell (fig.tFam p.C p.g) := by
  have ht := (matched_control fig p.hC (g_mem_anchor fig p.hB)).mem_Ioo.1
  apply lt_sqrt_of_sq_lt
  linarith only [pow_le_pow_left₀ ht.le (p.t_g_lt_of_D_g hD).le 2]

theorem incomingCoeff_lt_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    p.incomingCoeff < -2048 / 10000 := by
  have ht := (matched_control fig p.hC (g_mem_anchor fig p.hB)).mem_Ioo.1
  have h : 9618 / 10000 < sin p.q * ell (fig.tFam p.C p.g) / fig.tFam p.C p.g := by
    rw [lt_div_iff₀ ht]
    have he := mul_lt_mul_of_pos' p.sin_q_bounds_tight.1 (p.ell_t_g_gt_of_D_g hD)
      (by norm_num) p.sin_q_pos
    linarith only [he, p.t_g_lt_of_D_g hD]
  exact (sub_lt_sub p.cos_q_lt h).trans_le (by norm_num)

theorem oU_final_re_hi (hD : D_g fig p.C (p.g, p.q) = 0) (hτ : p.τ.re < 9338 / 10000) :
    (p.oU p.g).re < 892 / 1000 := by
  have hc : 2048 / 10000 < -p.incomingCoeff := by
    linarith only [p.incomingCoeff_lt_of_D_g hD]
  have hn := mul_lt_mul_of_pos hc p.cos_g_gt (by norm_num) (lt_trans (by norm_num) p.cos_g_gt)
  have hgap : 9338 / 10000 + 2048 / 10000 * (959 / 1000) <
      9338 / 10000 - p.incomingCoeff * cos p.g := by linarith only [hn]
  have hdrop := mul_lt_mul_of_pos' p.κ_lower_of_ode hgap (by norm_num) p.κ_pos
  rw [p.oU_final_re]
  linarith only [hdrop, mul_lt_mul_of_pos_left hτ (sub_pos.mpr p.κ_lt_one)]

end RunTemplates

end

end DelaunayChains.LimitFigure
