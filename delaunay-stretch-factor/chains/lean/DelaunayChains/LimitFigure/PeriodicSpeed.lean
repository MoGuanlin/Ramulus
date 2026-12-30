import DelaunayChains.LimitFigure.ContractionUpper

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem runSpeed_div_height_eq {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1) :
    runSpeed h t / h = t / (ell t + ell t ^ 2) := by
  have hc := ell_pos ht
  calc
    _ = (1 - ell t) / (t * ell t) := by
      unfold runSpeed
      field_simp [ht.1.ne']
    _ = _ := by
      rw [div_eq_div_iff (mul_pos ht.1 hc).ne' (add_pos hc (sq_pos_of_pos hc)).ne']
      linear_combination -ell t * ell_sq ht

theorem ell_add_sq_bounds {t : ℝ} (ht : t ∈ Icc (56 / 100 : ℝ) (638 / 1000)) :
    ell t + ell t ^ 2 ∈ Icc (260528 / 100000 - 1948 / 1000 * t) (261 / 100 - 195 / 100 * t) := by
  have hs := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  have htangent := sq_nonneg (t - 6 / 10)
  have hl : 1248 / 1000 - 75 / 100 * t ≤ ell t := by
    apply le_sqrt_of_sq_le
    linarith only [hs, ht.1]
  have hu : ell t ≤ 125 / 100 - 75 / 100 * t := by
    rw [ell, sqrt_le_iff]
    exact ⟨by linarith only [ht.2], by linarith only [htangent]⟩
  rw [ell_sq (show t ∈ Ioo (0 : ℝ) 1 from
    Icc_subset_Ioo (by norm_num) (by norm_num) ht)]
  exact ⟨by linarith only [hl, hs], by linarith only [hu, htangent]⟩

theorem runSpeed_div_height_affine {h t y : ℝ} (hh : 0 < h)
    (hy : y ∈ Icc (0 : ℝ) (1151 / 10000)) (ht : 56 / 100 ≤ t)
    (hl : 634 / 1000 - 66 / 100 * y < t) (hu : t < 638 / 1000 - 66 / 100 * y) :
    runSpeed h t / h ∈ Ioo (459 / 1000 - 825 / 1000 * y) (47 / 100 - 8 / 10 * y) := by
  have ht' : t ∈ Icc (56 / 100 : ℝ) (638 / 1000) := ⟨ht, by linarith only [hu, hy.1]⟩
  have ht₀ : t ∈ Ioo (0 : ℝ) 1 := Icc_subset_Ioo (by norm_num) (by norm_num) ht'
  obtain ⟨hc, hd⟩ := ell_add_sq_bounds ht'
  have hp := add_pos (ell_pos ht₀) (sq_pos_of_pos (ell_pos ht₀))
  rw [runSpeed_div_height_eq hh ht₀, mem_Ioo]
  constructor
  · refine lt_trans (b := 125 / 100 * t - 3335 / 10000) (by linarith only [hl]) ?_
    rw [lt_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left hd (by linarith only [ht])).trans_lt ?_
    linarith only [sq_nonneg (t - 5975 / 10000), ht'.2]
  · have hc' : 260528 / 100000 - 1948 / 1000 * (638 / 1000 - 66 / 100 * y) ≤
        ell t + ell t ^ 2 := by linarith only [hu, hc]
    rw [div_lt_iff₀ hp]
    refine hu.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left hc' (by linarith only [hy.2])))
    linarith only [hy.1, mul_le_mul_of_nonneg_right hy.2 hy.1]

def speedPrimitive (k a b y : ℝ) : ℝ :=
  a * y - (b + k * a) / 2 * y ^ 2 + k * b / 3 * y ^ 3

theorem hasDerivAt_speedPrimitive (z k a b j x : ℝ) :
    HasDerivAt (fun u => z * speedPrimitive k a b (u - j))
      (z * (1 - k * (x - j)) * (a - b * (x - j))) x := by
  have hd := (hasDerivAt_id' x).sub_const j
  have hs := (hd.const_mul a).sub ((hd.pow 2).const_mul ((b + k * a) / 2))
  refine ((hs.add ((hd.pow 3).const_mul (k * b / 3))).const_mul z).congr_deriv ?_
  ring

private theorem speedPrimitive_bounds {y : ℝ} (hy : y ∈ Ioo (1149 / 10000) (1151 / 10000)) :
    4285 / 100000 < speedPrimitive (1683 / 1000) (459 / 1000) (825 / 1000) y ∧
    speedPrimitive 1 (47 / 100) (8 / 10) y < 4613 / 100000 := by
  have hl (n : ℕ) := pow_le_pow_left₀ (by norm_num) hy.1.le n
  have hu (n : ℕ) := pow_le_pow_left₀ (le_trans (by norm_num) hy.1.le) hy.2.le n
  unfold speedPrimitive
  exact ⟨by linarith only [hy.1, hu 2, hl 3], by linarith only [hy.2, hl 2, hu 3]⟩

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_control_affine (hD : D_g fig p.C (p.g, p.q) = 0) {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.t x ∈ Ioo (634 / 1000 - 66 / 100 * (x - p.j)) (638 / 1000 - 66 / 100 * (x - p.j)) := by
  have hl := p.U_control_lower hx
  have hu := p.U_control_upper_of_D_g hD hx
  unfold controlBarrier at hl
  unfold controlCeiling at hu
  exact ⟨by linarith only [hl, sq_nonneg (x - p.j)], by linarith only [hu, p.U_span_lt]⟩

theorem U_v_div_height_bounds (hD : D_g fig p.C (p.g, p.q) = 0)
    {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.v x / p.U.h x ∈ Ioo (459 / 1000 - 825 / 1000 * (x - p.j))
      (47 / 100 - 8 / 10 * (x - p.j)) := by
  obtain ⟨hl, hu⟩ := p.U_control_affine hD hx
  exact runSpeed_div_height_affine (p.isRun_U.positive x hx) (mem_Icc_of_Ico (p.U_elapsed hx))
    (p.isRun_U.scalar.control x hx).1.1 hl hu

theorem U_height_lower_affine {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    sin p.w * (1 - 1683 / 1000 * (x - p.j)) ≤ p.U.h x := by
  have hy := p.U_elapsed hx
  rw [p.isRun_U.scalar.height_eq hx, runHeight, p.U_initial.1]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (one_sub_le_exp_neg _)) p.sin_w_pos.le
  linarith only [p.U_integral_reciprocal_upper hx, hy.1, mul_le_mul_of_nonneg_right hy.2.le hy.1]

theorem U_height_upper_affine {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.h x ≤ sin p.w * (1 - (x - p.j)) := by
  have hr (u) (hu : u ∈ Icc p.j p.g) : -p.U.radius u ≤ -sin p.w := by
    have ht : p.U.t u ≤ 82382 / 100000 := by
      linarith only [p.U_control_upper hu, hu.1, p.U_span_lt]
    rw [neg_le_neg_iff, PlanarRun.radius, le_div_iff₀ (p.isRun_U.control_mem hu).1]
    exact (mul_le_mul_of_nonneg_left ht p.sin_w_pos.le).trans (p.U_height_lower_of_ode hu).le
  have hd (u) (_ : u ∈ Icc p.j p.g) :=
    ((hasDerivAt_id' u).const_mul (-sin p.w)).hasDerivWithinAt (s := Icc p.j p.g)
  have h := increment_le_of_deriv_le (fun _ hu => p.isRun_U.height hu) hd
    (fun u hu => by simpa only [mul_one] using hr u hu) hx
  rw [p.U_initial.1] at h
  linarith only [h]

theorem U_speed_bounds (hD : D_g fig p.C (p.g, p.q) = 0) {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    let y := x - p.j
    p.U.v x ∈ Ioo (sin p.w * (1 - 1683 / 1000 * y) * (459 / 1000 - 825 / 1000 * y))
      (sin p.w * (1 - y) * (47 / 100 - 8 / 10 * y)) := by
  have hh := p.isRun_U.positive x hx
  have hy := (p.U_elapsed hx).2
  obtain ⟨hl, hu⟩ := p.U_v_div_height_bounds hD hx
  rw [lt_div_iff₀ hh, mul_comm] at hl
  rw [div_lt_iff₀ hh, mul_comm] at hu
  constructor
  · exact (mul_le_mul_of_nonneg_right (p.U_height_lower_affine hx)
      (by linarith only [hy])).trans_lt hl
  · exact hu.trans_le (mul_le_mul_of_nonneg_right (p.U_height_upper_affine hx)
      (by linarith only [hy]))

theorem U_label_gain_bounds (hD : D_g fig p.C (p.g, p.q) = 0)
    {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    let y := x - p.j
    p.U.FA x - p.U.FA p.j ∈ Icc
      (sin p.w * speedPrimitive (1683 / 1000) (459 / 1000) (825 / 1000) y)
      (sin p.w * speedPrimitive 1 (47 / 100) (8 / 10) y) := by
  have hd (u) (hu : u ∈ Icc p.j p.g) := p.isRun_U.short_label hu
  have hp (k a b u : ℝ) (_ : u ∈ Icc p.j p.g) :=
    (hasDerivAt_speedPrimitive (sin p.w) k a b p.j u).hasDerivWithinAt (s := Icc p.j p.g)
  have hz (k a b : ℝ) : speedPrimitive k a b 0 = 0 := by simp [speedPrimitive]
  constructor
  · simpa only [sub_self, hz, mul_zero, sub_zero] using
      increment_le_of_deriv_le (hp (1683 / 1000) (459 / 1000) (825 / 1000)) hd
        (fun _ hu => (p.U_speed_bounds hD hu).1.le) hx
  · simpa only [sub_self, hz, mul_zero, sub_zero] using
      increment_le_of_deriv_le hd (hp 1 (47 / 100) (8 / 10))
        (fun _ hu => by simpa only [one_mul] using (p.U_speed_bounds hD hu).2.le) hx

theorem U_label_gain_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    p.U.FA p.g - p.U.FA p.j ∈ Ioo (1257 / 1000000) (1355 / 1000000) := by
  obtain ⟨hl, hu⟩ := p.U_label_gain_bounds hD (right_mem_Icc.mpr p.order.2.le)
  obtain ⟨ha, hb⟩ := speedPrimitive_bounds p.U_span_bounds
  obtain ⟨hw, hw'⟩ := p.sin_w_bounds_tight
  exact ⟨lt_of_lt_of_le (lt_trans (by norm_num) (mul_lt_mul_of_pos' hw ha
      (by norm_num) p.sin_w_pos)) hl,
    hu.trans_lt ((mul_lt_mul_of_pos hw' hb p.sin_w_pos (by norm_num)).trans (by norm_num))⟩

theorem stationary_U_label_gain (fig : LimitFigureBounds) :
    let p := stationary fig
    p.U.FA p.g - p.U.FA p.j ∈ Ioo (1257 / 1000000) (1355 / 1000000) :=
  (stationary fig).U_label_gain_of_D_g (angularGradient_star fig).1

theorem stationary_periodic_labels (fig : LimitFigureBounds) :
    let p := stationary fig
    p.f ∈ Ioo (0 : ℝ) (1 / 10) ∧ p.Linf ∈ Ioo (0 : ℝ) (11 / 100) := by
  let p := stationary fig
  have hf : p.f ∈ Ioo (0 : ℝ) (1 / 10) := by
    obtain ⟨hl, hu⟩ := stationary_U_label_gain fig
    rw [p.U_initial.2.2] at hl hu
    unfold f
    exact ⟨by linarith only [hl, p.sin_w_pos], by linarith only [hu, p.sin_w_bounds.2]⟩
  have hk := sub_pos.mpr p.κ_lt_one
  refine ⟨hf, div_pos hf.1 hk, (div_lt_iff₀ hk).mpr ?_⟩
  linarith only [hf.2, (stationary_κ_bounds fig).2]

end RunTemplates

end

end DelaunayChains.LimitFigure
