import DelaunayChains.LimitFigure.PlacedDisks

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped InnerProductSpace

noncomputable section

theorem inner_unitDir_coords (z : ℂ) (s : ℝ) :
    ⟪z, unitDir s⟫_ℝ = z.re * cos s + z.im * sin s := by
  rw [inner_unitDir, Complex.mul_re, unitDir_re, unitDir_im, cos_neg, sin_neg,
    mul_neg, sub_neg_eq_add]

namespace IsPlanarRun

variable {C a g : ℝ} {R : PlanarRun} (S : IsPlanarRun C a g R)
  (fig : LimitFigureBounds) (hI : Icc a g ⊆ J_anchor fig.H)
  (hC : C ∈ boxI) (ht : EqOn R.t (fig.tFam C) (Icc a g))

include S hI hC ht

theorem strictMonoOn_abscissae :
    StrictMonoOn (fun x => (R.A x).re) (Icc a g) ∧
    StrictMonoOn (fun x => (R.Y x).re) (Icc a g) := by
  have hA (x : ℝ) (hx : x ∈ Icc a g) : 0 < ⟪R.velA x, unitDir 0⟫_ℝ := by
    rw [PlanarRun.velA, inner_neg_I_mul_unitDir, sub_zero, PlanarRun.alpha, ht hx]
    exact mul_pos (S.speeds hx).1
      (lt_trans (by norm_num) (fig.hstrip_angles C hC x (hI hx)).1)
  have hY (x : ℝ) (hx : x ∈ Icc a g) : 0 < ⟪R.velY x, unitDir 0⟫_ℝ := by
    rw [PlanarRun.velY, inner_I_mul_unitDir, zero_sub, sin_neg, PlanarRun.beta, ht hx]
    exact mul_pos (S.speeds hx).2.2.1
      (lt_trans (by norm_num) (fig.hstrip_angles C hC x (hI hx)).2.2.2.1)
  simpa only [inner_unitDir_coords, cos_zero, sin_zero, mul_one, mul_zero, add_zero] using
    And.intro (strictMonoOn_projection S.short hA)
      (strictMonoOn_projection (fun _ hx => S.long hx) hY)

end IsPlanarRun

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig) {x θ : ℝ}

theorem u_bounds : 3989 / 10000 < p.u ∧ p.u < 399 / 1000 := fig.hstrip_u _ p.hB

theorem U_abscissae :
    StrictMonoOn (fun x => (p.AU x).re) (Icc p.j p.g) ∧
    StrictMonoOn (fun x => (p.YU x).re) (Icc p.j p.g) :=
  p.isRun_U.strictMonoOn_abscissae fig (p.U_subset_M.trans p.M_subset_anchor) p.hC
    (fun _ _ => rfl)

theorem U_ordinates :
    StrictMonoOn (fun x => (p.AU x).im) (Icc p.j p.g) ∧
    StrictAntiOn (fun x => (p.YU x).im) (Icc p.j p.g) := by
  have angles (x : ℝ) (hx : x ∈ Icc p.j p.g) :=
    fig.hstrip_angles p.C p.hC x (p.M_subset_anchor (p.U_subset_M hx))
  have hA (x : ℝ) (hx : x ∈ Icc p.j p.g) :
      0 < ⟪Complex.I * p.U.v x * unitDir (-p.U.alpha x), unitDir (π / 2)⟫_ℝ := by
    rw [inner_I_mul_unitDir, sin_pi_div_two_sub, cos_neg]
    exact mul_pos (p.isRun_U.speeds hx).1 (lt_trans (by norm_num) (angles x hx).2.2.1)
  have hY (x : ℝ) (hx : x ∈ Icc p.j p.g) : 0 < ⟪p.U.velY x, unitDir (π / 2)⟫_ℝ := by
    have hx' : -400 / 1000 ≤ x := by linarith only [hx.1, p.neg_j, p.u_bounds.2]
    rw [PlanarRun.velY, inner_I_mul_unitDir, sin_pi_div_two_sub]
    exact mul_pos (p.isRun_U.speeds hx).2.2.1
      (lt_trans (by norm_num) ((angles x hx).2.2.2.2 hx'))
  simpa only [AU, YU, Complex.conj_im, inner_unitDir_coords, cos_pi_div_two, sin_pi_div_two,
    mul_zero, zero_add, mul_one] using
    And.intro (strictMonoOn_projection (fun _ hx => p.isRun_U.conj_short hx) hA)
      (strictMonoOn_projection (fun _ hx => p.isRun_U.long hx) hY).neg

theorem AU_im_lt_YU_im (hx : x ∈ Icc p.j p.g) : (p.AU x).im < (p.YU x).im := by
  have hc := (anchor_angle_signs fig (p.M_subset_anchor (p.U_subset_M hx))).1
  rw [p.YU_eq, Complex.add_im, lt_add_iff_pos_right]
  simpa using mul_pos (mul_pos two_pos (p.isRun_U.positive x hx)) hc

theorem E_re_lt_Df_re : p.E.re < p.Df.re := by
  have hu : 0 < sin p.u := sin_pos_of_pos_of_lt_pi (by linarith only [p.u_bounds.1])
    (by linarith only [p.u_bounds.2, one_le_pi_div_two])
  rw [← sub_pos, p.Df_re_sub_E_re]
  exact mul_pos (mul_pos two_pos p.sin_w_pos) hu

theorem USites_relative_E {b : ℂ × ℝ} (hb : b ∈ p.USites) :
    b = (p.E, 0) ∨ p.E.re < b.1.re ∧ b.1.im < p.E.im := by
  have hj := left_mem_Icc.mpr p.order.2.le
  obtain ⟨hA, hY⟩ := p.U_abscissae
  have hy := p.U_ordinates.2
  rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · change _ ∨ p.E.re < (p.AU x).re ∧ (p.AU x).im < p.E.im
    refine .inr ⟨p.E_re_lt_Df_re.trans_le ?_, (p.AU_im_lt_YU_im hx).trans_le ?_⟩
    · rw [← p.U_initial.2.1]
      exact hA.monotoneOn hj hx hx.1
    · rw [← p.U_long_initial.1]
      exact hy.antitoneOn hj hx hx.1
  · change (p.YU x, p.U.FY x) = _ ∨ p.E.re < (p.YU x).re ∧ (p.YU x).im < p.E.im
    rcases hx.1.eq_or_lt with rfl | h
    · exact .inl (Prod.ext p.U_long_initial.1 p.U_long_initial.2)
    · rw [← p.U_long_initial.1]
      exact .inr ⟨hY hj hx h, hy hj hx h⟩

theorem switch_im_strictMonoOn :
    StrictMonoOn (fun θ => (unitDir θ).im) (Icc (p.g - p.q) (p.g + p.q)) := by
  have hg := abs_le.mp p.hB.1
  have hq := abs_le.mp p.hB.2
  unfold g0_center at hg
  unfold q0_center at hq
  simp only [unitDir_im]
  apply strictMonoOn_sin.mono
  apply Icc_subset_Icc <;> linarith only [hg, hq, one_le_pi_div_two]

theorem switch_im_lt_E (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
    (unitDir θ).im < p.E.im := by
  have hlt := hθ.2.trans_lt p.switch_arc_order.2
  exact p.switch_im_strictMonoOn ⟨hθ.1, hlt.le⟩ (right_mem_Icc.mpr (hθ.1.trans hlt.le)) hlt

theorem switch_projection_eq (θ : ℝ) :
    ⟪unitDir θ - p.E, unitDir p.g⟫_ℝ = cos (θ - p.g) - cos p.q := by
  rw [E, inner_sub_left, inner_unitDir_unitDir, inner_unitDir_unitDir, add_sub_cancel_left]

theorem Bf_projection : ⟪p.Bf - p.E, unitDir p.g⟫_ℝ = 0 := by
  rw [Bf, p.switch_projection_eq, show p.g - p.q - p.g = -p.q by ring, cos_neg, sub_self]

theorem switch_projection_pos (hθ : θ ∈ Ioc (p.g - p.q) (p.u - p.w)) :
    0 < ⟪unitDir θ - p.E, unitDir p.g⟫_ℝ := by
  have h : |θ - p.g| < p.q := abs_lt.mpr
    ⟨by linarith only [hθ.1], by linarith only [hθ.2, p.switch_arc_order.2]⟩
  rw [p.switch_projection_eq, sub_pos, ← cos_abs (θ - p.g)]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) p.q_mem.2.le h

variable {b : ℂ × ℝ}

theorem periodSites_cases (hb : b ∈ p.periodSites) :
    b = (p.E, 0) ∨ b.1.im < p.E.im ∧
      (b = (p.Bf, p.switchLabel (p.g - p.q)) ∨ 0 < ⟪b.1 - p.E, unitDir p.g⟫_ℝ) := by
  rcases hb with (rfl | ⟨θ, hθ, rfl⟩) | hu
  · exact .inl rfl
  · refine .inr ⟨p.switch_im_lt_E hθ, ?_⟩
    rcases hθ.1.eq_or_lt with rfl | h
    · exact .inl rfl
    · exact .inr (p.switch_projection_pos ⟨h, hθ.2⟩)
  · rcases p.USites_relative_E hu with h | ⟨hx, hy⟩
    · exact .inl h
    refine .inr ⟨hy, .inr ?_⟩
    obtain ⟨hc, hs⟩ := anchor_angle_signs fig (g_mem_anchor fig p.hB)
    rw [inner_unitDir_coords, Complex.sub_re, Complex.sub_im]
    exact add_pos (mul_pos (sub_pos.mpr hx) hc) (mul_pos_of_neg_of_neg (sub_neg.mpr hy) hs)

theorem periodSites_projection (hb : b ∈ p.periodSites) :
    b.1.im ≤ p.E.im ∧ 0 ≤ ⟪b.1 - p.E, unitDir p.g⟫_ℝ := by
  rcases p.periodSites_cases hb with rfl | ⟨hi, h⟩
  · simp
  refine ⟨hi.le, ?_⟩
  rcases h with rfl | hp
  · exact p.Bf_projection.symm.le
  · exact hp.le

theorem periodSites_im_eq_iff (hb : b ∈ p.periodSites) :
    b.1.im = p.E.im ↔ b = (p.E, 0) := by
  refine ⟨fun he => (p.periodSites_cases hb).resolve_right (fun h => h.1.ne he), ?_⟩
  rintro rfl
  rfl

theorem periodSites_projection_eq_iff (hb : b ∈ p.periodSites) :
    ⟪b.1 - p.E, unitDir p.g⟫_ℝ = 0 ↔
      b = (p.E, 0) ∨ b = (p.Bf, p.switchLabel (p.g - p.q)) := by
  constructor
  · intro he
    rcases p.periodSites_cases hb with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr (h.resolve_right he.not_gt)
  · rintro (rfl | rfl)
    · simp
    · exact p.Bf_projection

end RunTemplates

end

end DelaunayChains.LimitFigure
