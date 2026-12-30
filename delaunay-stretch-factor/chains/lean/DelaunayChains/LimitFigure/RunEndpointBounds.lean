import DelaunayChains.LimitFigure.ContractionLower

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem IsRun.integral_reciprocal_le {C a g x : ℝ} {s h X F : ℝ → ℝ}
    (R : IsRun C a g s h X F) (hx : x ∈ Icc a g) :
    (∫ u in a..x, 1 / s u) ≤ (x - a) / (56 / 100) := by
  have hI : Icc a x ⊆ Icc a g := Icc_subset_Icc le_rfl hx.2
  have hs (u) (hu : u ∈ Icc a x) : 1 / s u ≤ 1 / (56 / 100) + 0 * (u - a) := by
    rw [zero_mul, add_zero]
    exact one_div_le_one_div_of_le (by norm_num) (R.control u (hI hu)).1.1
  simpa only [zero_div, zero_mul, add_zero, div_mul_eq_mul_div, one_mul] using
    R.integral_reciprocal_upper hx hs

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_integral_reciprocal_lt {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    (∫ u in p.j..x, 1 / p.U.t u) < 206 / 1000 :=
  (p.U_integral_reciprocal_lt_of_ode hx).trans (by norm_num)

theorem U_height_lower {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    sin p.w * (812 / 1000) < p.U.h x :=
  lt_trans (mul_lt_mul_of_pos_left (by norm_num) p.sin_w_pos) (p.U_height_lower_of_ode hx)

theorem κ_lower : 3635 / 100000 < p.κ :=
  lt_trans (by norm_num) p.κ_lower_of_ode

theorem U_end_eq_S_one : p.AU p.g = p.S 1 p.E ∧ p.YU p.g = p.S 1 p.Bf :=
  ⟨p.U_end.1, p.U_end.2.1⟩

theorem AU_re_hi (hτ : p.τ.re ∈ Ioo (9337 / 10000) (9338 / 10000)) :
    (p.AU p.g).re < 933 / 1000 := by
  rw [p.U_end_eq_S_one.1, p.S_one_re]
  have h := sub_lt_sub hτ.1 p.E_re_bounds.2
  have hd := mul_lt_mul_of_pos' p.κ_lower h (by norm_num) p.κ_pos
  exact (sub_lt_sub hτ.2 hd).trans (by norm_num)

theorem AU_im_hi (hτ : p.τ.im ∈ Ioo (3643 / 10000) (3644 / 10000)) :
    (p.AU p.g).im < 363 / 1000 := by
  rw [p.U_end_eq_S_one.1, p.S_one_im]
  have h := sub_lt_sub p.E_bounds.2.1 hτ.2
  have hd := mul_lt_mul_of_pos' p.κ_lower h (by norm_num) p.κ_pos
  exact (sub_lt_sub hτ.2 hd).trans (by norm_num)

theorem YU_re_hi (hτ : p.τ.re ∈ Ioo (9337 / 10000) (9338 / 10000)) :
    (p.YU p.g).re < 920 / 1000 := by
  rw [p.U_end_eq_S_one.2, p.S_one_re]
  have h := sub_lt_sub hτ.1 p.Bf_bounds.1.2
  have hd := mul_lt_mul_of_pos' p.κ_lower h (by norm_num) p.κ_pos
  exact (sub_lt_sub hτ.2 hd).trans (by norm_num)

theorem YU_im_lo (hτ : p.τ.im ∈ Ioo (3643 / 10000) (3644 / 10000)) :
    408 / 1000 < (p.YU p.g).im := by
  rw [p.U_end_eq_S_one.2, p.S_one_im, ← neg_sub p.τ.im p.Bf.im, mul_neg, sub_neg_eq_add]
  have h := sub_lt_sub hτ.1 p.Bf_im_hi
  have hd := mul_lt_mul_of_pos' p.κ_lower h (by norm_num) p.κ_pos
  exact lt_trans (by norm_num) (add_lt_add hτ.1 hd)

theorem d_bounds (hκ : p.κ < 371 / 10000)
    (hr : p.τ.re ∈ Ioo (9337 / 10000) (9338 / 10000))
    (hi : p.τ.im ∈ Ioo (3643 / 10000) (3644 / 10000)) :
    p.d.re ∈ Ioo (899 / 1000) (900 / 1000) ∧
    p.d.im ∈ Ioo (377 / 1000) (378 / 1000) := by
  have scaled {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo a b) :
      p.κ * t ∈ Ioo (3635 / 100000 * a) (371 / 10000 * b) :=
    ⟨mul_lt_mul_of_pos' p.κ_lower ht.1 ha p.κ_pos,
      mul_lt_mul_of_pos' hκ ht.2 (ha.trans ht.1) (by norm_num)⟩
  have hx := scaled (by norm_num) hr
  have hy := scaled (by norm_num) hi
  have hd : p.S 1 0 = p.d := by simp
  rw [← hd, p.S_one_re, p.S_one_im, Complex.zero_re, Complex.zero_im, sub_zero,
    zero_sub, mul_neg, sub_neg_eq_add]
  constructor
  · exact ⟨lt_trans (by norm_num) (sub_lt_sub hr.1 hx.2),
      (sub_lt_sub hr.2 hx.1).trans (by norm_num)⟩
  · exact ⟨lt_trans (by norm_num) (add_lt_add hi.1 hy.1),
      (add_lt_add hi.2 hy.2).trans (by norm_num)⟩

end RunTemplates

end

end DelaunayChains.LimitFigure
