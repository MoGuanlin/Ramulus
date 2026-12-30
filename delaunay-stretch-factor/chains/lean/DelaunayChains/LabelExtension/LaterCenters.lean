import DelaunayChains.LabelExtension.LaterDisks

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set
open scoped InnerProductSpace

variable {τ d z : Pt} {κ : ℝ}

namespace Switch

variable (N : LimitFigureBounds)

theorem endAngle_lt : endAngle N < 36966 / 100000 := by
  obtain ⟨hg, hq⟩ : |N.g_star - g0_center| ≤ 1 / 10 ^ 6 ∧
      |N.q_star - q0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1
  rw [abs_le, g0_center] at hg
  rw [abs_le, q0_center] at hq
  have hq₀ : 0 < N.q_star := by linarith only [hq.1]
  have hqu : N.q_star < 71226 / 100000 := by linarith only [hq.2]
  have hw := N.hwfun_spec _ hq₀ (by linarith only [hqu, one_le_pi_div_two])
  have hs : sin N.q_star < 653565 / 1000000 := by
    refine (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [hq₀, pi_pos])
      (by linarith only [one_le_pi_div_two]) hqu).trans ?_
    exact (sin_lt_sub_cube_add_pow_five (by norm_num)).trans (by norm_num)
  unfold endAngle
  linarith only [hg.2, hw.2.2, sin_le hw.1.le, hs]

theorem end_coordinates :
    93244 / 100000 < cos (endAngle N) ∧ sin (endAngle N) < 3613 / 10000 := by
  have hp := (angle_bounds N).2.1
  have hu : endAngle N < π / 2 := by linarith only [endAngle_lt N, one_le_pi_div_two]
  have hs : sin (endAngle N) < 3613 / 10000 := by
    refine (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [hp, pi_pos])
      (by linarith only [one_le_pi_div_two]) (endAngle_lt N)).trans ?_
    exact (sin_lt_sub_cube_add_pow_five (by norm_num)).trans (by norm_num)
  have hc := cos_pos_of_mem_Ioo (x := endAngle N) ⟨by linarith only [hp, pi_pos], hu⟩
  have hs₀ := sin_pos_of_pos_of_lt_pi hp (hu.trans (by linarith only [pi_pos]))
  refine ⟨?_, hs⟩
  rw [← sq_lt_sq₀ (by norm_num) hc.le, cos_sq']
  linarith only [(sq_lt_sq₀ hs₀.le (by norm_num)).mpr hs]

theorem tip_determinant (ht : PeriodTipBounds τ) :
    23 / 10000 < ⟪tangent (endAngle N), τ⟫_ℝ := by
  obtain ⟨hc, hs⟩ := end_coordinates N
  rw [inner_coordinates]
  change _ < -sin (endAngle N) * x τ + cos (endAngle N) * y τ
  rw [neg_mul, add_comm, ← sub_eq_add_neg]
  exact lt_trans (by norm_num) (sub_lt_sub
    (mul_lt_mul_of_pos hc ht.ordinate.1 (by norm_num) ht.y_pos)
    (mul_lt_mul_of_pos' hs ht.abscissa.2 ht.x_pos (by norm_num)))

theorem center_signs_of_dist_lt (ht : PeriodTipBounds τ) (hd : dist z τ < 23 / 10000) :
    0 < x z ∧ 0 < y z ∧ 0 < ⟪tangent (endAngle N), z⟫_ℝ := by
  have hx : dist (x z) (x τ) < 23 / 10000 := (PiLp.dist_apply_le z τ 0).trans_lt hd
  have hy : dist (y z) (y τ) < 23 / 10000 := (PiLp.dist_apply_le z τ 1).trans_lt hd
  rw [Real.dist_eq] at hx hy
  refine ⟨by linarith only [(abs_lt.mp hx).1, ht.abscissa.1],
    by linarith only [(abs_lt.mp hy).1, ht.ordinate.1], ?_⟩
  have he := real_inner_le_norm (tangent (endAngle N)) (τ - z)
  rw [inner_sub_right, norm_tangent, one_mul, ← dist_eq_norm, dist_comm] at he
  linarith only [he, hd, tip_determinant N ht]

end Switch

open Switch

theorem PeriodTipBounds.first_center_bounds (ht : PeriodTipBounds τ)
    (hk : PeriodScaleBounds κ) (hfix : τ = d + κ • conjPt τ) :
    x d ∈ Ioo (899 / 1000) (900 / 1000) ∧ y d ∈ Ioo (377 / 1000) (378 / 1000) := by
  have hx : x τ = x d + κ * x τ := congrArg x hfix
  have hy : y τ = y d + κ * -y τ := congrArg y hfix
  have hxl := mul_lt_mul_of_pos hk.lower ht.abscissa.1 (by norm_num) ht.x_pos
  have hxu := mul_lt_mul_of_pos hk.upper ht.abscissa.2 hk.pos (by norm_num)
  have hyl := mul_lt_mul_of_pos hk.lower ht.ordinate.1 (by norm_num) ht.y_pos
  have hyu := mul_lt_mul_of_pos hk.upper ht.ordinate.2 hk.pos (by norm_num)
  exact ⟨⟨by linarith only [hx, ht.abscissa.1, hxu], by linarith only [hx, ht.abscissa.2, hxl]⟩,
    ⟨by linarith only [hy, ht.ordinate.1, hyl], by linarith only [hy, ht.ordinate.2, hyu]⟩⟩

namespace UnitPeriod.Tests

variable {N : LimitFigureBounds} {P : UnitPeriod N} {D : Disk} {l : ℕ} {X : Pt}
  (h : P.Tests τ) (hk : PeriodScaleBounds κ) (hfix : τ = d + κ • conjPt τ) (hl : 1 ≤ l)
include h hk hfix hl

theorem later_center_signs (hD : D ∈ P.disks) :
    0 < x (periodDisk τ hk.pos l D).center ∧ 0 < y (periodDisk τ hk.pos l D).center ∧
      0 < ⟪tangent (endAngle N), (periodDisk τ hk.pos l D).center⟫_ℝ := by
  rcases hD with rfl | ⟨s, hs, rfl⟩
  · rcases hl.eq_or_lt with rfl | hdeep
    · have he : (periodDisk τ hk.pos 1 unitDisk).center = d := by
        change periodMap τ κ 1 0 = d
        rw [periodMap_one_of_fixed hfix, map_zero, smul_zero, add_zero]
      rw [he]
      obtain ⟨hx, hy⟩ := h.tip.first_center_bounds hk hfix
      have hx₀ := lt_trans (by norm_num : (0 : ℝ) < 899 / 1000) hx.1
      exact ⟨hx₀, lt_trans (by norm_num) hy.1, lt_trans (by norm_num)
        (det_lower N h.fan ⟨hx₀, hx.2⟩ hy.1 (by norm_num))⟩
    · apply center_signs_of_dist_lt N h.tip
      refine (hk.dist_lt (show 2 ≤ l from hdeep) (h.disk_bounds P.unitDisk_mem_disks).1).trans ?_
      linarith only [(sq_lt_sq₀ hk.pos.le (by norm_num)).mpr hk.upper]
  · apply center_signs_of_dist_lt N h.tip
    refine (hk.dist_lt hl (h.run_bounds hs).center_dist).trans ?_
    rw [pow_one]
    linarith only [hk.upper]

theorem later_arc_power_lt (hD : D ∈ P.disks) (hX : X ∈ arc N)
    (hne : X ≠ normal (endAngle N)) :
    (periodDisk τ hk.pos l D).power (normal (endAngle N)) < (periodDisk τ hk.pos l D).power X := by
  obtain ⟨hx, hy, hdet⟩ := h.later_center_signs hk hfix hl hD
  exact power_lt_on_arc N hx hy hdet hX hne

end UnitPeriod.Tests
end DelaunayChains.LabelExtension
