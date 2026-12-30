import DelaunayChains.LabelExtension.AnchoredRuns
import DelaunayChains.LabelExtension.RunPower

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set

namespace Switch

variable (N : LimitFigureBounds)

def startAngle : ℝ := N.g_star - N.q_star

def endAngle : ℝ := N.g_star + N.q_star - N.wfun N.q_star - N.wfun N.q_star

def apex : Pt := normal (N.g_star + N.q_star)

def arc : Set Pt := normal '' Icc (startAngle N) (endAngle N)

theorem angle_bounds :
    startAngle N ∈ Ioo (-1) 0 ∧ endAngle N ∈ Ioo 0 (37 / 100) := by
  obtain ⟨hg, hq⟩ : |N.g_star - g0_center| ≤ 1 / 10 ^ 6 ∧
      |N.q_star - q0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1
  rw [abs_le, g0_center] at hg
  rw [abs_le, q0_center] at hq
  have hw : 293 / 10000 < N.wfun N.q_star ∧ N.wfun N.q_star < 294 / 10000 :=
    N.hstrip_w _ N.hrootA.2.1
  have hu : 3989 / 10000 < N.g_star + N.q_star - N.wfun N.q_star ∧
      N.g_star + N.q_star - N.wfun N.q_star < 399 / 1000 := N.hstrip_u _ N.hrootA.2.1
  unfold startAngle endAngle
  exact ⟨⟨by linarith only [hg, hq], by linarith only [hg, hq]⟩,
    ⟨by linarith only [hu, hw], by linarith only [hu, hw]⟩⟩

theorem end_mem_arc : normal (endAngle N) ∈ arc N :=
  ⟨_, right_mem_Icc.mpr ((angle_bounds N).1.2.trans (angle_bounds N).2.1).le, rfl⟩

theorem arc_y_strictMonoOn :
    StrictMonoOn (fun θ => y (normal θ)) (Icc (startAngle N) (endAngle N)) := by
  obtain ⟨hl, hu⟩ := angle_bounds N
  exact strictMonoOn_sin.mono (Icc_subset_Icc
    (by linarith [hl.1, one_le_pi_div_two]) (by linarith [hu.2, one_le_pi_div_two]))

theorem arc_injOn : InjOn normal (Icc (startAngle N) (endAngle N)) :=
  fun _ hθ _ hφ he => (arc_y_strictMonoOn N).injOn hθ hφ (congrArg y he)

theorem arc_x_min {θ : ℝ} (hθ : θ ∈ Icc (startAngle N) (endAngle N)) :
    min (x (normal (startAngle N))) (x (normal (endAngle N))) ≤ x (normal θ) := by
  obtain ⟨hl, hu⟩ := angle_bounds N
  change min (cos (startAngle N)) (cos (endAngle N)) ≤ cos θ
  rcases le_total θ 0 with h | h
  · apply min_le_of_left_le
    simpa only [cos_neg] using cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h)
      (show -startAngle N ≤ π by linarith [hl.1, one_le_pi_div_two]) (neg_le_neg hθ.1)
  · exact min_le_of_right_le
      (cos_le_cos_of_nonneg_of_le_pi h (by linarith [hu.2, one_le_pi_div_two]) hθ.2)

theorem arc_x_isLeast :
    IsLeast (x '' arc N) (min (x (normal (startAngle N))) (x (normal (endAngle N)))) := by
  have h := ((angle_bounds N).1.2.trans (angle_bounds N).2.1).le
  constructor
  · rcases min_choice (x (normal (startAngle N))) (x (normal (endAngle N))) with he | he
    · exact ⟨_, ⟨_, left_mem_Icc.mpr h, rfl⟩, he.symm⟩
    · exact ⟨_, ⟨_, right_mem_Icc.mpr h, rfl⟩, he.symm⟩
  · rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact arc_x_min N hθ

variable (hf : SwitchEndpoints (apex N) (normal (startAngle N)) (normal (endAngle N)))
include hf

theorem arc_bounds {z : Pt} (hz : z ∈ arc N) :
    x z ∈ Ioc (54 / 100) 1 ∧ y z ∈ Ioo (-84 / 100) (362 / 1000) := by
  obtain ⟨θ, hθ, rfl⟩ := hz
  obtain ⟨hl, hu⟩ := (arc_y_strictMonoOn N).monotoneOn.mapsTo_Icc hθ
  have hmin := lt_min (show 54 / 100 < x (normal (startAngle N)) by linarith [hf.start_x_lo])
    (show 54 / 100 < x (normal (endAngle N)) by linarith [hf.end_x_lo])
  exact ⟨⟨hmin.trans_le (arc_x_min N hθ), cos_le_one θ⟩,
    ⟨lt_of_lt_of_le (by linarith [hf.start_y_lo]) hl, hu.trans_lt hf.end_y.2⟩⟩

theorem apex_notMem_arc : apex N ∉ arc N := by
  intro hz
  linarith only [(arc_bounds N hf hz).2.2, hf.apex_y]

end Switch

open Switch

structure UnitPeriod (N : LimitFigureBounds) where
  U : PositiveRun
  anchored : U.Anchored N
  start : U.a = j_arg N.wfun N.g_star N.q_star
  short_start : conjPt (U.site .short U.a) = normal (endAngle N)
  long_start : conjPt (U.site .long U.a) = apex N

namespace UnitPeriod

variable {N : LimitFigureBounds} (P : UnitPeriod N)

def sites : Set Pt := insert (apex N) (arc N ∪ conjPt '' P.U.sites)

structure Tests (τ : Pt) : Prop where
  fan : SwitchEndpoints (apex N) (normal (startAngle N)) (normal (endAngle N))
  run : OutgoingEndpoints (conjPt (P.U.site .short P.U.g)) (conjPt (P.U.site .long P.U.g))
    (conjPt (P.U.disk P.U.a).center) (conjPt (P.U.disk P.U.g).center) (P.U.disk P.U.a).radius
  tip : PeriodTipBounds τ

structure RunBounds (τ : Pt) (s : ℝ) : Prop where
  short_x : x (conjPt (P.U.site .short s)) ∈ Ioo (932 / 1000) (933 / 1000)
  short_y : y (conjPt (P.U.site .short s)) ∈ Ioo (361 / 1000) (363 / 1000)
  long_x : x (conjPt (P.U.site .long s)) ∈ Ioo (909 / 1000) (920 / 1000)
  long_y : y (conjPt (P.U.site .long s)) ∈ Ioc (408 / 1000) (y (apex N))
  center_x : x (conjPt (P.U.disk s).center) ∈ Ioo (888 / 1000) (892 / 1000)
  center_y : y (conjPt (P.U.disk s).center) ∈ Ioo (374 / 1000) (376 / 1000)
  center_dist : dist (conjPt (P.U.disk s).center) τ < 5 / 100
  radius : (P.U.disk s).radius < 47 / 1000

private theorem dist_lt_of_coordinates {z τ : Pt} {a b r : ℝ}
    (hx : |x z - x τ| < a) (hy : |y z - y τ| < b) (hr : 0 ≤ r)
    (hsq : a ^ 2 + b ^ 2 < r ^ 2) : dist z τ < r := by
  rw [← sq_lt_sq₀ dist_nonneg hr, dist_sq_coordinates]
  exact (add_lt_add (sq_lt_sq.mpr (hx.trans_le (le_abs_self _)))
    (sq_lt_sq.mpr (hy.trans_le (le_abs_self _)))).trans hsq

namespace Tests

variable {P} {τ : Pt} (h : P.Tests τ)
include h

theorem run_bounds {s : ℝ} (hs : s ∈ Icc P.U.a P.U.g) : P.RunBounds τ s := by
  obtain ⟨hm, ha⟩ := P.anchored.shape_U P.start
  have hAx := (hm.conj_site_x_strictMonoOn .short).monotoneOn.mapsTo_Icc hs
  have hAy := hm.conj_short_y_strictMonoOn.monotoneOn.mapsTo_Icc hs
  have hYx := (hm.conj_site_x_strictMonoOn .long).monotoneOn.mapsTo_Icc hs
  have hYy := (hm.conj_long_y_strictAntiOn ha).antitoneOn.mapsTo_Icc hs
  rw [P.short_start] at hAx hAy
  rw [P.long_start] at hYx hYy
  have hx := hm.conj_center_x_strictMonoOn.monotoneOn.mapsTo_Icc hs
  have hy := hm.conj_center_y_strictMonoOn.monotoneOn.mapsTo_Icc hs
  have hox := And.intro (h.run.center_x_lo.trans_le hx.1) (hx.2.trans_lt h.run.center_x_hi)
  have hoy := And.intro (h.run.center_y_lo.trans_le hy.1) (hy.2.trans_lt h.run.center_y_hi)
  refine ⟨⟨h.fan.end_x_lo.trans_le hAx.1, hAx.2.trans_lt h.run.short_x_hi⟩,
    ⟨h.fan.end_y.1.trans_le hAy.1, hAy.2.trans_lt h.run.short_y_hi⟩,
    ⟨h.fan.apex_x_lo.trans_le hYx.1, hYx.2.trans_lt h.run.long_x_hi⟩,
    ⟨h.run.long_y_lo.trans_le hYy.1, hYy.2⟩, hox, hoy, ?_,
    (P.U.radius_strictAntiOn.antitoneOn.mapsTo_Icc hs).2.trans_lt h.run.radius_hi⟩
  refine dist_lt_of_coordinates (a := 458 / 10000) (b := 117 / 10000) ?_ ?_
    (by norm_num) (by norm_num)
  · rw [abs_lt]
    constructor <;> linarith only [hox, h.tip.abscissa]
  · rw [abs_lt]
    constructor <;> linarith only [hoy, h.tip.ordinate]

theorem site_coordinates {z : Pt} (hz : z ∈ P.sites) :
    x z ∈ Ioc (54 / 100) 1 ∧ y z ∈ Ioc (-84 / 100) (y (apex N)) ∧
      (y z < 363 / 1000 ∨ 408 / 1000 < y z) := by
  rw [sites, mem_insert_iff, mem_union] at hz
  rcases hz with rfl | hz | ⟨z, hz, rfl⟩
  · exact ⟨⟨by linarith only [h.fan.apex_x_lo], cos_le_one _⟩,
      ⟨by linarith only [h.fan.apex_y], le_rfl⟩, Or.inr (by linarith only [h.fan.apex_y])⟩
  · obtain ⟨hx, hy⟩ := arc_bounds N h.fan hz
    exact ⟨hx, ⟨hy.1, by linarith only [hy.2, h.fan.apex_y]⟩,
      Or.inl (by linarith only [hy.2])⟩
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hz
    have hb := h.run_bounds hs
    cases i with
    | short =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inl hb.short_y.2⟩
      · linarith only [hb.short_x.1]
      · linarith only [hb.short_x.2]
      · linarith only [hb.short_y.1]
      · linarith only [hb.short_y.2, h.fan.apex_y]
    | long =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, hb.long_y.2⟩, Or.inr hb.long_y.1⟩
      · linarith only [hb.long_x.1]
      · linarith only [hb.long_x.2]
      · linarith only [hb.long_y.1]

theorem site_offsets {z : Pt} (hz : z ∈ P.sites) :
    |x z - x τ| < 394 / 1000 ∧ |y z - y τ| < 1205 / 1000 := by
  obtain ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, _⟩ := h.site_coordinates hz
  rw [abs_lt, abs_lt]
  constructor
  · constructor <;> linarith only [hxl, hxu, h.tip.abscissa]
  · constructor <;> linarith only [hyl, hyu, h.fan.apex_y, h.tip.ordinate]

theorem site_bounds {z : Pt} (hz : z ∈ P.sites) :
    x z ∈ Ioc (54 / 100) 1 ∧ y z ∈ Ioc (-84 / 100) (y (apex N)) ∧
      y (apex N) < 416 / 1000 ∧ dist z τ < 13 / 10 := by
  obtain ⟨hx, hy, _⟩ := h.site_coordinates hz
  obtain ⟨hdx, hdy⟩ := h.site_offsets hz
  exact ⟨hx, hy, by linarith only [h.fan.apex_y],
    dist_lt_of_coordinates hdx hdy (by norm_num) (by norm_num)⟩

theorem tip_notMem : τ ∉ P.sites := by
  intro hτ
  rcases (h.site_coordinates hτ).2.2 with hl | hu
  · linarith only [hl, h.tip.ordinate]
  · linarith only [hu, h.tip.ordinate]

end Tests
end UnitPeriod
end DelaunayChains.LabelExtension
