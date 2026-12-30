import DelaunayChains.LimitFigure.StationaryBracket

namespace DelaunayChains.LimitFigure

open ODEModel Set

noncomputable section

variable {fig : LimitFigureBounds} {C g q : ℝ} {y : ℝ × ℝ}

theorem isAnchoredRoot_of_interior_min (hC : C ∈ boxI) (hy : y ∈ interior boxB)
    (hmin : IsMinOn (D fig C) boxB y) (hd : D fig C y = 0) :
    IsAnchoredRoot fig.H fig.wfun fig.tFam C y.1 y.2 := by
  have hl := hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hy)
  have hg : IsLocalMin (fun s => D fig C (s, y.2)) y.1 :=
    hl.comp_continuous (g := fun s : ℝ => (s, y.2)) (b := y.1) (by fun_prop)
  have hq : IsLocalMin (fun r => D fig C (y.1, r)) y.2 :=
    hl.comp_continuous (g := fun r : ℝ => (y.1, r)) (b := y.2) (by fun_prop)
  have dg := hasDerivAt_D_g fig hC hy
  have dq := hasDerivAt_D_q fig hC (interior_subset hy)
  exact ⟨hC, interior_subset hy, fig.htFam_anchor C hC, hd,
    dg.congr_deriv (hg.hasDerivAt_eq_zero dg), dq.congr_deriv (hq.hasDerivAt_eq_zero dq)⟩

theorem angularSlope_eq_zero_of_root
    (hr : IsAnchoredRoot fig.H fig.wfun fig.tFam C g q) (v : ℝ × ℝ) :
    angularSlope fig C (g, q) v = 0 := by
  obtain ⟨hg, hq⟩ := angularGradient_eq_zero_of_root fig (y := (g, q)) hr
  simp only [angularSlope, hg, hq, zero_mul, zero_add]

namespace StationaryChecks

variable (B : StationaryChecks fig)
include B

theorem isAnchoredRoot_minAngles (hC : C ∈ boxI) (he : m fig C = 0) :
    let p := minAngles fig hC
    IsAnchoredRoot fig.H fig.wfun fig.tFam C p.1 p.2 :=
  isAnchoredRoot_of_interior_min hC (B.m_eq_zero_bounds hC he).2.2
    (isMinOn_minAngles fig hC) ((D_minAngles fig hC).trans he)

theorem isMinOn_D_of_root (hr : IsAnchoredRoot fig.H fig.wfun fig.tFam C g q) :
    IsMinOn (D fig C) boxB (g, q) := by
  refine isMinOn_iff.mpr fun y hy => ?_
  have h := B.D_quadratic_lower hr.1 hr.2.1 hy
  dsimp only at h
  rw [angularSlope_eq_zero_of_root hr, add_zero] at h
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

theorem isAnchoredRoot_iff_minAngles (hC : C ∈ boxI) :
    IsAnchoredRoot fig.H fig.wfun fig.tFam C g q ↔
      m fig C = 0 ∧ (g, q) = minAngles fig hC := by
  constructor
  · intro hr
    have hy := (isMinOn_D_iff fig hC hr.2.1).mp (B.isMinOn_D_of_root hr)
    exact ⟨((D_eq_m_iff fig hC hr.2.1).mpr hy).symm.trans hr.2.2.2.1, hy⟩
  · rintro ⟨he, hy⟩
    have hr := B.isAnchoredRoot_minAngles hC he
    rwa [← hy] at hr

theorem existsUnique_isAnchoredRoot :
    ∃! p : ℝ × ℝ × ℝ, IsAnchoredRoot fig.H fig.wfun fig.tFam p.1 p.2.1 p.2.2 := by
  obtain ⟨C, ⟨hC, he⟩, hu⟩ := B.existsUnique_m_eq_zero
  refine ⟨(C, minAngles fig hC), B.isAnchoredRoot_minAngles hC he, ?_⟩
  rintro ⟨c, g, q⟩ hr
  obtain ⟨hm, hy⟩ := (B.isAnchoredRoot_iff_minAngles hr.1).mp hr
  have hc : c = C := hu c ⟨hr.1, hm⟩
  subst c
  exact Prod.ext rfl hy

theorem eq_star_of_root (hr : IsAnchoredRoot fig.H fig.wfun fig.tFam C g q) :
    C = fig.C_star ∧ g = fig.g_star ∧ q = fig.q_star := by
  have h := B.existsUnique_isAnchoredRoot.unique (y₁ := (C, g, q))
    (y₂ := (fig.C_star, fig.g_star, fig.q_star)) hr fig.hrootA
  simpa only [Prod.mk.injEq] using h

theorem root_interior (hr : IsAnchoredRoot fig.H fig.wfun fig.tFam C g q) :
    |C - c0_center| < 1 / 10 ^ 13 ∧ C ∈ interior boxI ∧ (g, q) ∈ interior boxB := by
  obtain ⟨hm, hy⟩ := (B.isAnchoredRoot_iff_minAngles hr.1).mp hr
  rw [hy]
  exact B.m_eq_zero_bounds hr.1 hm

theorem angularLength_le_of_root (hr : IsAnchoredRoot fig.H fig.wfun fig.tFam C g q)
    (hy : y ∈ boxB) :
    3 / 1000 * angularLength (y - (g, q)) ≤ ‖angularGradient fig C y‖ := by
  rcases (angularLength_nonneg (y - (g, q))).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact norm_nonneg _
  have hs := B.angularSlope_sub_ge hr.1 hr.2.1 hy
  dsimp only at hs
  rw [angularSlope_eq_zero_of_root hr, sub_zero] at hs
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc, ← sq]
  exact hs.trans ((le_abs_self _).trans (abs_angularSlope_le fig C y _))

theorem angularLength_lt_of_root (hr : IsAnchoredRoot fig.H fig.wfun fig.tFam C g q) :
    angularLength (centerAngles - (g, q)) < 1 / 10 ^ 9 := by
  have h := (B.angularLength_le_of_root hr centerAngles_mem_boxB).trans_lt
    (B.norm_angularGradient_near (B.root_interior hr).1.le)
  linarith only [h]

theorem root_bounds (hr : IsAnchoredRoot fig.H fig.wfun fig.tFam C g q) :
    |C - c0_center| < 1 / 10 ^ 13 ∧
      |g - g0_center| < 1 / 10 ^ 9 ∧ |q - q0_center| < 1 / 10 ^ 9 := by
  have hs := B.angularLength_lt_of_root hr
  obtain ⟨hg, hq⟩ := abs_le_angularLength (centerAngles - (g, q))
  rw [abs_sub_comm g, abs_sub_comm q]
  exact ⟨(B.root_interior hr).1, hg.trans_lt hs, hq.trans_lt hs⟩

theorem C_star_enclosure :
    1593498601846073 / 10 ^ 15 < fig.C_star ∧ fig.C_star < 1593498601846273 / 10 ^ 15 :=
  B.m_eq_zero_enclosure fig.hrootA.1 ((B.isAnchoredRoot_iff_minAngles fig.hrootA.1).mp fig.hrootA).1

end StationaryChecks

def realizationBox : Set (ℝ × ℝ × ℝ) :=
  Icc (c0_center - 1 / 10 ^ 13) (c0_center + 1 / 10 ^ 13) ×ˢ
    (Icc (g0_center - 1 / 10 ^ 9) (g0_center + 1 / 10 ^ 9) ×ˢ
      Icc (q0_center - 1 / 10 ^ 9) (q0_center + 1 / 10 ^ 9))

theorem isCompact_realizationBox : IsCompact realizationBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem mem_realizationBox_iff {p : ℝ × ℝ × ℝ} :
    p ∈ realizationBox ↔ |p.1 - c0_center| ≤ 1 / 10 ^ 13 ∧
      |p.2.1 - g0_center| ≤ 1 / 10 ^ 9 ∧ |p.2.2 - q0_center| ≤ 1 / 10 ^ 9 := by
  simp only [realizationBox, mem_prod, ← Real.closedBall_eq_Icc, Metric.mem_closedBall, Real.dist_eq]

theorem mem_interior_realizationBox_iff {p : ℝ × ℝ × ℝ} :
    p ∈ interior realizationBox ↔ |p.1 - c0_center| < 1 / 10 ^ 13 ∧
      |p.2.1 - g0_center| < 1 / 10 ^ 9 ∧ |p.2.2 - q0_center| < 1 / 10 ^ 9 := by
  simp only [realizationBox, interior_prod_eq, mem_prod, interior_Icc, ← Real.ball_eq_Ioo,
    Metric.mem_ball, Real.dist_eq]

theorem realizationBox_subset : realizationBox ⊆ interior boxI ×ˢ interior boxB := by
  intro p hp
  obtain ⟨hc, hg, hq⟩ := mem_realizationBox_iff.mp hp
  refine ⟨?_, mem_interior_boxB_iff_abs_lt.mpr ⟨hg.trans_lt (by norm_num), hq.trans_lt (by norm_num)⟩⟩
  rw [boxI, interior_Icc, ← Real.ball_eq_Ioo, Metric.mem_ball, Real.dist_eq]
  exact hc.trans_lt (by norm_num)

theorem StationaryChecks.star_mem_interior_realizationBox (B : StationaryChecks fig) :
    (fig.C_star, fig.g_star, fig.q_star) ∈ interior realizationBox :=
  mem_interior_realizationBox_iff.mpr (B.root_bounds fig.hrootA)

theorem StationaryChecks.stationary_mem_realizationBox (B : StationaryChecks fig) :
    let p := RunTemplates.stationary fig
    (p.C, p.g, p.q) ∈ realizationBox :=
  interior_subset B.star_mem_interior_realizationBox

end

end DelaunayChains.LimitFigure
