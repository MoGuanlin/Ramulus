import DelaunayChains.LimitFigure
import DelaunayChains.LabelExtension.FirstTrajectory
import DelaunayChains.LabelExtension.OutgoingPeriod

noncomputable section

namespace DelaunayChains.FigureMesh

open LimitFigure LabelExtension Set
open LimitFigure.RunTemplates (stationary)
open Complex (I)
open scoped ComplexConjugate

theorem toPt_unitDir (s : ℝ) : toPt (unitDir s) = normal s :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨unitDir_re s, unitDir_im s⟩)

theorem toPt_tangent (s : ℝ) : toPt (I * unitDir s) = tangent s := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ?_)
  change (I * unitDir s).re = -Real.sin s ∧ (I * unitDir s).im = Real.cos s
  simp

theorem conjPt_toPt (z : ℂ) : conjPt (toPt z) = toPt (conj z) :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

theorem starPt_toPt (z : ℂ) : starPt (toPt z) = toPt (pointStar z) := by
  change -conjPt (toPt z) = _
  rw [conjPt_toPt, pointStar, map_neg]

theorem toPt_real_mul (a : ℝ) (z : ℂ) : toPt (a * z) = a • toPt z := by
  rw [← Complex.real_smul, map_smul]

structure RunMatch {R : PositiveRun} {b : ℝ} (F : R.ShortLabel b) (r : PlanarRun)
    (s : ℝ) : Prop where
  height : R.height s = r.h s
  short : R.site .short s = toPt (r.A s)
  long : R.site .long s = toPt (r.Y s)
  shortLabel : F.value s = r.FA s
  longLabel : F.along .long s = r.FY s
  radius : (R.disk s).radius = r.radius s
  center : (R.disk s).center = toPt (r.center s)

private theorem match_of_short {R : PositiveRun} {b s : ℝ} {F : R.ShortLabel b} {r : PlanarRun}
    (hs : s ∈ Icc R.a R.g) (ht : R.t s = r.t s) (hh : R.height s = r.h s)
    (ha : R.site .short s = toPt (r.A s)) (hf : F.value s = r.FA s) : RunMatch F r s := by
  have hr : (R.disk s).radius = r.radius s := by
    have hp : 0 < R.t s := lt_trans (by norm_num) (R.strip s hs).1
    rw [PlanarRun.radius, ← ht, ← hh, PositiveRun.height, mul_div_cancel_right₀ _ hp.ne']
  refine ⟨hh, ha, ?_, hf, ?_, hr, ?_⟩
  · have gap : 2 * I * r.h s * unitDir s = ↑(2 * r.h s) * (I * unitDir s) := by
      push_cast
      ring
    rw [R.long_eq hs, ha, hh, PlanarRun.Y, gap, map_sub, toPt_real_mul, toPt_tangent]
  · change F.value s - 2 * R.height s = _
    rw [hf, hh, PlanarRun.FY]
  · rw [← sub_sub_cancel (R.site .short s) (R.disk s).center, R.radial .short s hs,
      ha, hr, ht, PlanarRun.center, map_sub, toPt_real_mul, toPt_unitDir]
    rfl

variable (N : LimitFigureBounds) {s : ℝ}

abbrev mainRun : MainRun N := (FirstTrajectory.canonical N).mainRun
abbrev mainLabel : (mainRun N).run.ShortLabel (2 * N.H) := (FirstTrajectory.canonical N).shortLabel
abbrev period : UnitPeriod N := (mainRun N).outgoingPeriod
abbrev outgoingLabel : (period N).U.ShortLabel (2 * Real.sin (N.wfun N.q_star)) :=
  (mainRun N).outgoingLabel (mainLabel N)

private def projected : FirstTrajectory N where
  h := (stationary N).M.h
  A s := toPt ((stationary N).M.A s)
  F := (stationary N).M.FA
  h_start := (stationary N).M_initial.1
  A_start := by
    rw [(stationary N).M_initial.2.1, P, Zf, toPt_tangent]
    rfl
  F_start := (stationary N).M_initial.2.2
  h_deriv _ hs := (stationary N).isRun_M.height hs
  A_deriv s hs := by
    refine (hasDerivWithinAt_toPt ((stationary N).isRun_M.short s hs)).congr_deriv ?_
    rw [PlanarRun.velA, mul_comm (-I), mul_assoc, neg_mul, toPt_real_mul, map_neg, toPt_tangent]
    rfl
  F_deriv _ hs := (stationary N).isRun_M.short_label hs

theorem canonical_eqOn :
    let J := Icc (-N.H) N.g_star
    let T := FirstTrajectory.canonical N
    let r := (stationary N).M
    EqOn T.h r.h J ∧ EqOn T.A (toPt ∘ r.A) J ∧ EqOn T.F r.FA J :=
  (FirstTrajectory.canonical N).unique (projected N)

theorem mainRun_match (hs : s ∈ Icc (-N.H) N.g_star) :
    RunMatch (mainLabel N) (stationary N).M s := by
  obtain ⟨hh, ha, hf⟩ := canonical_eqOn N
  exact match_of_short hs rfl (((FirstTrajectory.canonical N).mainRun_height hs).trans (hh hs))
    (ha hs) (hf hs)

theorem lambda₀_eq : (mainRun N).lambda₀ = (stationary N).lambda0 := by
  have hj := Ioo_subset_Icc_self (mainRun N).j_mem
  exact congrArg (Real.sin (N.wfun N.q_star) / ·) (mainRun_match N hj).height

theorem outgoing_match (hs : s ∈ Icc (stationary N).j N.g_star) :
    RunMatch (outgoingLabel N) (stationary N).U s := by
  have hj := mainRun_match N (Ioo_subset_Icc_self (mainRun N).j_mem)
  have hm := mainRun_match N ((stationary N).U_subset_M hs)
  obtain ⟨hh, ha, hf⟩ := (stationary N).U_from_M hs
  refine match_of_short hs rfl ?_ ?_ ?_
  · rw [(mainRun N).outgoingPeriod_height hs, lambda₀_eq, hm.height, hh]
  · apply conjPt.injective
    rw [(mainRun N).outgoingPeriod_site .short hs, lambda₀_eq, hm.short, hj.short,
      conjPt_toPt, ← RunTemplates.AU, ha, map_add, toPt_real_mul, ← conjPt_toPt, map_sub toPt,
      RunTemplates.Df, toPt_unitDir]
    rfl
  · change 2 * Real.sin (N.wfun N.q_star) + (mainRun N).lambda₀ *
      ((mainLabel N).value s - (mainLabel N).value (ODEModel.j_arg N.wfun N.g_star N.q_star)) = _
    rw [lambda₀_eq, hm.shortLabel, hj.shortLabel, hf]
    rfl

theorem switch_apex : Switch.apex N = toPt (stationary N).E :=
  (toPt_unitDir _).symm

theorem mainScale_eq : (mainRun N).scale = (stationary N).R :=
  congrArg (· / Real.sin N.q_star) (mainRun_match N (right_mem_Icc.mpr
    (FirstTrajectory.times N).1.le)).height

theorem mainOrigin_eq : (mainRun N).origin = toPt (stationary N).O := by
  have hg := mainRun_match N (right_mem_Icc.mpr (FirstTrajectory.times N).1.le)
  rw [MainRun.origin, (mainRun N).anchored.finish, hg.short, mainScale_eq, switch_apex,
    RunTemplates.O, map_sub, toPt_real_mul]
  rfl

theorem periodScale_eq : (period N).scale = (stationary N).κ := by
  rw [period, MainRun.outgoingPeriod_scale, lambda₀_eq, mainScale_eq,
    RunTemplates.κ_eq_lambda0_mul_R]

theorem periodOrigin_eq : (period N).origin = toPt (stationary N).d := by
  have hg := outgoing_match N (right_mem_Icc.mpr (stationary N).order.2.le)
  rw [UnitPeriod.origin, (period N).anchored.finish, hg.short, periodScale_eq, switch_apex,
    conjPt_toPt, conjPt_toPt, RunTemplates.d, map_sub, toPt_real_mul]
  rfl

theorem periodTip_eq : (period N).tip = toPt (stationary N).τ := by
  symm
  apply ((period N).fixed_iff _).mp
  rw [periodOrigin_eq, periodScale_eq, conjPt_toPt, ← toPt_real_mul, ← map_add,
    (stationary N).τ_fixed]

theorem switchEndpoints : SwitchEndpoints (Switch.apex N)
    (normal (Switch.startAngle N)) (normal (Switch.endAngle N)) := by
  rw [switch_apex, ← toPt_unitDir, ← toPt_unitDir]
  obtain ⟨ex, ey⟩ := (stationary N).E_bounds
  obtain ⟨bx, bY⟩ := (stationary N).Bf_bounds
  obtain ⟨dx, dy⟩ := (stationary N).Df_bounds
  exact ⟨ex.1, ey, bx.1, bY.1, bY.2, dx.1, dy⟩

theorem outgoingEndpoints :
    let U := (period N).U
    OutgoingEndpoints (conjPt (U.site .short U.g)) (conjPt (U.site .long U.g))
      (conjPt (U.disk U.a).center) (conjPt (U.disk U.g).center) (U.disk U.a).radius := by
  dsimp only
  have hj := left_mem_Icc.mpr (stationary N).order.2.le
  have hg := right_mem_Icc.mpr (stationary N).order.2.le
  have start := outgoing_match N (s := (period N).U.a) hj
  have finish := outgoing_match N (s := (period N).U.g) hg
  rw [finish.short, finish.long, start.center, finish.center, start.radius]
  simp only [conjPt_toPt]
  have h := RunTemplates.stationary_periodEndpointChecks N
  obtain ⟨ax, ay⟩ := h.AU_bounds hg
  obtain ⟨yx, yy⟩ := h.YU_bounds hg
  obtain ⟨ox, oy⟩ := h.oU_coordinates hj
  obtain ⟨ox', oy'⟩ := h.oU_coordinates hg
  exact ⟨ax.2, ay.2, yx.2, yy.1, ox.1, oy.1, ox'.2, oy'.2,
    (stationary N).U_radius_initial_bounds.2⟩

theorem periodTipBounds : PeriodTipBounds (period N).tip := by
  rw [periodTip_eq]
  have h := RunTemplates.stationary_periodEndpointChecks N
  exact ⟨h.τ_re, h.τ_im⟩

theorem periodScaleBounds : PeriodScaleBounds (period N).scale := by
  rw [periodScale_eq]
  have h := RunTemplates.stationary_κ_bounds N
  exact ⟨h.1, h.2⟩

theorem periodTests : (period N).Tests (period N).tip :=
  ⟨switchEndpoints N, outgoingEndpoints N, periodTipBounds N⟩

theorem mainEndOrdinates_iff :
    let R := (mainRun N).run
    let p := stationary N
    MainEndOrdinates (R.site .short R.g) (R.site .long R.g) ↔
      -76 / 1000 < (p.M.A p.g).im ∧ (p.M.Y p.g).im < -817 / 1000 := by
  dsimp only
  have hg := mainRun_match N (s := (mainRun N).run.g)
    (right_mem_Icc.mpr (FirstTrajectory.times N).1.le)
  rw [hg.short, hg.long]
  exact ⟨fun h => ⟨h.short_lo, h.long_hi⟩, fun h => ⟨h.1, h.2⟩⟩

theorem placementBounds_iff :
    let p := stationary N
    PlacementBounds (mainRun N).origin (mainRun N).scale ↔
      509 / 1000 < p.O.re ∧ p.O.im < -321 / 1000 ∧ p.R < 592 / 1000 := by
  dsimp only
  rw [mainOrigin_eq, mainScale_eq]
  exact ⟨fun h => ⟨h.origin_x_lo, h.origin_y_hi, h.scale_hi⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end DelaunayChains.FigureMesh
