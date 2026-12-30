import DelaunayChains.LabelExtension.FutureSwitch

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set
open scoped InnerProductSpace

theorem inner_sub_normal (X V : Pt) (s : ℝ) :
    ⟪X - V, normal s⟫_ℝ = (x X - x V) * cos s + (y X - y V) * sin s :=
  inner_coordinates ..

namespace Switch

variable (N : LimitFigureBounds)

theorem incoming_angle : -(3 / 10) < N.g_star ∧ N.g_star < 0 := by
  have hg : |N.g_star - g0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.1
  rw [abs_le, g0_center] at hg
  constructor <;> linarith only [hg]

theorem abs_sin_g_lt : |sin N.g_star| < 281 / 1000 :=
  abs_lt.mpr ⟨by simpa only [neg_div] using N.hgeom_sin_g.1, N.hgeom_sin_g.2.trans (by norm_num)⟩

theorem cos_g_gt : 95 / 100 < cos N.g_star := by
  have hc : 0 < cos N.g_star := cos_pos_of_mem_Ioo
    ⟨by linarith only [(incoming_angle N).1, one_le_pi_div_two],
      (incoming_angle N).2.trans pi_div_two_pos⟩
  rw [← sq_lt_sq₀ (by norm_num) hc.le, cos_sq']
  linarith only [sq_lt_sq.mpr ((abs_sin_g_lt N).trans_le (le_abs_self _))]

theorem apex_x_lt (hf : SwitchEndpoints (apex N) (normal (startAngle N)) (normal (endAngle N))) :
    x (apex N) < 9097 / 10000 := by
  have hunit : x (apex N) ^ 2 + y (apex N) ^ 2 = 1 := cos_sq_add_sin_sq _
  have hx : 0 < x (apex N) := lt_trans (by norm_num) hf.apex_x_lo
  have hy : 0 < y (apex N) := lt_trans (by norm_num) hf.apex_y.1
  rw [← sq_lt_sq₀ hx.le (by norm_num)]
  linarith only [hunit, (sq_lt_sq₀ (by norm_num) hy.le).mpr hf.apex_y.1]

theorem start_projection :
    ⟪normal (startAngle N) - apex N, normal N.g_star⟫_ℝ = 0 := by
  rw [inner_sub_left, apex, inner_normal_normal, inner_normal_normal, startAngle,
    add_sub_cancel_left, show N.g_star - N.q_star - N.g_star = -N.q_star by ring,
    cos_neg, sub_self]

theorem arc_projection_pos {z : Pt} (hz : z ∈ arc N) (hne : z ≠ normal (startAngle N)) :
    0 < ⟪z - apex N, normal N.g_star⟫_ℝ := by
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hleft := hθ.1.lt_of_ne fun he => hne (congrArg normal he.symm)
  have hright := hθ.2
  unfold startAngle at hleft
  unfold endAngle at hright
  have hw : 293 / 10000 < N.wfun N.q_star := (N.hstrip_w _ N.hrootA.2.1).1
  have hq : |N.q_star - q0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.2
  rw [abs_le, q0_center] at hq
  have hd : |θ - N.g_star| < N.q_star :=
    abs_lt.mpr ⟨by linarith only [hleft], by linarith only [hright, hw]⟩
  rw [inner_sub_left, apex, inner_normal_normal, inner_normal_normal, add_sub_cancel_left,
    sub_pos, ← cos_abs (θ - N.g_star)]
  exact cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _)
    (by linarith only [hq.2, one_le_pi_div_two]) hd

end Switch

namespace UnitPeriod.Tests

open Switch

variable {N : LimitFigureBounds} {P : UnitPeriod N} {τ z X : Pt} {κ : ℝ}
variable (h : P.Tests τ)
include h

theorem tip_projection : 37 / 1000 < ⟪τ - apex N, normal N.g_star⟫_ℝ := by
  have hx : 24 / 1000 < x τ - x (apex N) := by
    linarith only [h.tip.abscissa.1, apex_x_lt N h.fan]
  have hy : 509 / 10000 < y (apex N) - y τ := by
    linarith only [h.fan.apex_y.1, h.tip.ordinate.2]
  have hs : 28 / 100 < -sin N.g_star := by linarith only [N.hgeom_sin_g.2]
  rw [inner_sub_normal, ← neg_mul_neg (y τ - y (apex N)), neg_sub]
  exact lt_trans (by norm_num) (add_lt_add
    (mul_lt_mul_of_pos hx (cos_g_gt N) (by norm_num) (lt_trans (by norm_num) (cos_g_gt N)))
    (mul_lt_mul_of_pos hy hs (by norm_num) (lt_trans (by norm_num) hs)))

theorem site_projection_pos (hz : z ∈ P.sites)
    (he : z ≠ apex N) (hb : z ≠ normal (startAngle N)) :
    0 < ⟪z - apex N, normal N.g_star⟫_ℝ := by
  have hy := (h.site_coordinates hz).2.1.2
  rcases hz with rfl | hz | ⟨p, hp, rfl⟩
  · exact (he rfl).elim
  · exact arc_projection_pos N hz hb
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hp
  have hx : x (apex N) < x (conjPt (P.U.site i s)) := by
    cases i with
    | short => exact (apex_x_lt N h.fan).trans (lt_trans (by norm_num) (h.run_bounds hs).short_x.1)
    | long =>
      have hlt := hs.1.lt_of_ne fun heq => he (heq ▸ P.long_start)
      rw [← P.long_start]
      exact ((P.anchored.shape_U P.start).1.conj_site_x_strictMonoOn .long)
        (left_mem_Icc.mpr P.U.ordered.le) hs hlt
  rw [inner_sub_normal]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr hx) (lt_trans (by norm_num) (cos_g_gt N)))
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy)
      (N.hgeom_sin_g.2.trans (by norm_num)).le)

variable (hk : PeriodScaleBounds κ)
include hk

theorem first_projection_change (hz : z ∈ P.sites) :
    -(37 / 1000) < ⟪periodMap τ κ 1 z - τ, normal N.g_star⟫_ℝ := by
  obtain ⟨hx, hy⟩ := h.site_offsets hz
  have hdx : |(x z - x τ) * cos N.g_star| < 394 / 1000 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_lt hx
  have hdy : |(y z - y τ) * sin N.g_star| < 1205 / 1000 * (281 / 1000) := by
    rw [abs_mul]
    exact mul_lt_mul_of_nonneg_of_pos hy (abs_sin_g_lt N).le (abs_nonneg _) (by norm_num)
  have hdrop : -(394 / 1000 + 1205 / 1000 * (281 / 1000)) <
      (x z - x τ) * cos N.g_star - (y z - y τ) * sin N.g_star := by
    linarith only [(abs_lt.mp hdx).1, (abs_lt.mp hdy).2]
  rw [periodMap_one, add_sub_cancel_left, real_inner_smul_left, inner_coordinates,
    x_conjPt, y_conjPt, neg_mul, ← sub_eq_add_neg]
  exact lt_trans (by linarith only [hk.upper]) (mul_lt_mul_of_pos_left hdrop hk.pos)

theorem later_y_lt (hX : X ∈ P.laterSites τ κ) : y X < y (apex N) := by
  have hd : dist X τ < κ * (13 / 10) := by
    rcases hX with rfl | hX
    · rw [dist_self]
      exact mul_pos hk.pos (by norm_num)
    obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.mp hX
    simpa only [pow_one] using hk.dist_lt (Nat.succ_pos l) (h.site_bounds hz).2.2.2
  have hy : dist (y X) (y τ) < κ * (13 / 10) := (PiLp.dist_apply_le X τ 1).trans_lt hd
  rw [Real.dist_eq] at hy
  linarith only [(abs_lt.mp hy).2, hk.upper, h.tip.ordinate.2, h.fan.apex_y.1]

theorem later_projection_pos (hX : X ∈ P.laterSites τ κ) :
    0 < ⟪X - apex N, normal N.g_star⟫_ℝ := by
  have hdrop : -(37 / 1000) < ⟪X - τ, normal N.g_star⟫_ℝ := by
    rcases later_cases hX with rfl | ⟨z, hz, rfl⟩ | ⟨l, hl, z, hz, rfl⟩
    · simp
    · exact h.first_projection_change hk hz
    · have hd := hk.dist_lt hl (h.site_bounds hz).2.2.2
      rw [dist_eq_norm] at hd
      have hb := neg_le_of_abs_le (abs_real_inner_le_norm (periodMap τ κ l z - τ) (normal N.g_star))
      rw [norm_normal, mul_one] at hb
      linarith only [hb, hd, (sq_lt_sq₀ hk.pos.le (by norm_num)).mpr hk.upper]
  rw [← sub_add_sub_cancel X τ (apex N), inner_add_left]
  linarith only [hdrop, h.tip_projection]

theorem forward_projection (hX : X ∈ P.forwardSites τ κ) :
    y X ≤ y (apex N) ∧ 0 ≤ ⟪X - apex N, normal N.g_star⟫_ℝ ∧
      (⟪X - apex N, normal N.g_star⟫_ℝ = 0 ↔ X = apex N ∨ X = normal (startAngle N)) := by
  rw [forwardSites_eq, mem_union] at hX
  refine ⟨hX.elim (fun hz => (h.site_coordinates hz).2.1.2) (fun hz => (h.later_y_lt hk hz).le),
    ?_⟩
  by_cases he : X = apex N ∨ X = normal (startAngle N)
  · have hz : ⟪X - apex N, normal N.g_star⟫_ℝ = 0 := by
      rcases he with rfl | rfl
      · simp
      · exact start_projection N
    exact ⟨hz.ge, iff_of_true hz he⟩
  · have hp := hX.elim (fun hz => h.site_projection_pos hz (not_or.mp he).1 (not_or.mp he).2)
      (h.later_projection_pos hk)
    exact ⟨hp.le, iff_of_false hp.ne' he⟩

end UnitPeriod.Tests
end DelaunayChains.LabelExtension
