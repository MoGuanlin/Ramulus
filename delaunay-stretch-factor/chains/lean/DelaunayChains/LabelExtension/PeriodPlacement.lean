import DelaunayChains.LabelExtension.RunRescaling
import DelaunayChains.LabelExtension.PeriodJoins

noncomputable section

namespace DelaunayChains.LabelExtension

open Filter ODEModel Real Set Switch Topology

theorem PositiveRun.height_strictAntiOn (R : PositiveRun) :
    StrictAntiOn R.height (Icc R.a R.g) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..)
    (fun _ hs => (R.hasDerivWithinAt_height hs).continuousWithinAt)
    (fun _ hs => (R.hasDerivWithinAt_height (interior_subset hs)).mono interior_subset)
    (fun s _ => neg_lt_zero.mpr (R.disk s).radius_pos)

namespace UnitPeriod

variable {N : LimitFigureBounds}

def ofRun (U : PositiveRun) (h : U.Anchored N)
    (ha : U.a = j_arg N.wfun N.g_star N.q_star)
    (hh : U.height U.a = sin (N.wfun N.q_star))
    (hD : conjPt (U.site .short U.a) = normal (endAngle N)) : UnitPeriod N where
  U := U
  anchored := h
  start := ha
  short_start := hD
  long_start := by
    have hA : U.site .short U.a = normal (U.a + N.wfun N.q_star) := by
      apply conjPt.injective
      rw [hD, conjPt_normal, ha, j_arg, endAngle]
      congr 1
      ring
    rw [U.long_eq (left_mem_Icc.mpr U.ordered.le), hh, hA, ← normal_chord,
      sub_sub_cancel, conjPt_normal, ha, j_arg, apex]
    congr 1
    ring

variable (P : UnitPeriod N)

def scale : ℝ := P.U.height P.U.g / sin N.q_star

theorem scale_pos : 0 < P.scale :=
  div_pos (P.U.height_pos (right_mem_Icc.mpr P.U.ordered.le)) (sin_q_pos N)

theorem end_height : P.U.height P.U.g = P.scale * sin N.q_star :=
  (div_mul_cancel₀ _ (sin_q_pos N).ne').symm

theorem scale_lt_rho : P.scale < rho_ratio N.wfun N.q_star := by
  have h := P.U.height_strictAntiOn (left_mem_Icc.mpr P.U.ordered.le)
    (right_mem_Icc.mpr P.U.ordered.le) P.U.ordered
  rw [show P.U.height P.U.a = _ from P.start_chord.1] at h
  exact div_lt_div_of_pos_right h (sin_q_pos N)

theorem scale_lt : P.scale < 5 / 100 :=
  P.scale_lt_rho.trans (N.hstrip_rho _ N.hrootA.2.1).2

theorem scale_lt_one : P.scale < 1 := P.scale_lt.trans (by norm_num)

def origin : Pt := conjPt (P.U.site .short P.U.g) - P.scale • conjPt (apex N)

def tip : Pt := !₂[x P.origin / (1 - P.scale), y P.origin / (1 + P.scale)]

theorem x_tip : x P.tip = x P.origin / (1 - P.scale) := rfl

theorem y_tip : y P.tip = y P.origin / (1 + P.scale) := rfl

theorem fixed_iff (z : Pt) : z = P.origin + P.scale • conjPt z ↔ z = P.tip := by
  have coords (w : Pt) : z = w ↔ x z = x w ∧ y z = y w :=
    ⟨fun e => ⟨congrArg x e, congrArg y e⟩, fun e => PiLp.ext (Fin.forall_fin_two.mpr e)⟩
  rw [coords, coords P.tip, P.x_tip, P.y_tip, eq_div_iff (sub_pos.mpr P.scale_lt_one).ne',
    eq_div_iff (add_pos zero_lt_one P.scale_pos).ne']
  change (x z = x P.origin + P.scale * x z ∧ y z = y P.origin + P.scale * -y z) ↔ _
  apply and_congr <;> constructor <;> intro h <;> linarith only [h]

theorem fixed : P.tip = P.origin + P.scale • conjPt P.tip := (P.fixed_iff _).mpr rfl

theorem short_end :
    conjPt (P.U.site .short P.U.g) = P.origin + P.scale • conjPt (apex N) := by
  rw [origin, sub_add_cancel]

theorem end_chord :
    conjPt (P.U.site .short P.U.g) - conjPt (P.U.site .long P.U.g) =
      P.scale • conjPt (apex N - normal (startAngle N)) := by
  rw [← map_sub, ← map_smul, P.U.site_sub (right_mem_Icc.mpr P.U.ordered.le),
    apex, startAngle, normal_chord, smul_smul, mul_left_comm P.scale, ← P.end_height,
    congrArg tangent P.anchored.finish]
  rfl

theorem long_end :
    conjPt (P.U.site .long P.U.g) = P.origin + P.scale • conjPt (normal (startAngle N)) := by
  refine sub_right_inj.mp (P.end_chord.trans ?_)
  rw [P.short_end, add_sub_add_left_eq_sub, ← smul_sub, map_sub]

theorem joins : P.Joins P.tip P.origin P.scale := ⟨P.fixed, P.short_end, P.long_end⟩

theorem joins_iff {τ d : Pt} {κ : ℝ} :
    P.Joins τ d κ ↔ τ = P.tip ∧ d = P.origin ∧ κ = P.scale := by
  constructor
  · intro h
    have hn : conjPt (apex N - normal (startAngle N)) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [conjPt.norm_map, apex, startAngle, normal_chord, norm_smul, norm_tangent, mul_one]
      exact norm_ne_zero_iff.mpr (mul_pos zero_lt_two (sin_q_pos N)).ne'
    have hk : κ = P.scale := by
      rw [← smul_left_inj hn, ← P.end_chord, h.short_end, h.long_end,
        add_sub_add_left_eq_sub, ← smul_sub, map_sub]
    subst κ
    have hd : d = P.origin := by rw [origin, h.short_end, add_sub_cancel_right]
    subst d
    exact ⟨(P.fixed_iff _).mp h.fixed, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact P.joins

theorem incoming : (P.U.inFrame (conjPt P.origin) P.scale_pos).Incoming N :=
  P.next_incoming P.scale_pos P.short_end P.long_end

theorem iterate_placement (l : ℕ) (z : Pt) :
    (fun w : Pt => P.origin + P.scale • conjPt w)^[l] z = periodMap P.tip P.scale l z := by
  induction l generalizing z with
  | zero => exact (periodMap_zero ..).symm
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, periodMap_add, periodMap_one_of_fixed P.fixed]

theorem level_end (l : ℕ) (i : RunSite) :
    periodMap P.tip P.scale l (conjPt (P.U.site i P.U.g)) =
      periodMap P.tip P.scale (l + 1) (entry N i) := by
  rw [periodMap_add, P.joins.periodMap_one_entry]

theorem tendsto_placement (z : Pt) :
    Tendsto (fun l => periodMap P.tip P.scale l z) atTop (𝓝 P.tip) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_periodMap_tip P.scale_pos.le]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one P.scale_pos.le P.scale_lt_one).mul_const (dist z P.tip)

end UnitPeriod
end DelaunayChains.LabelExtension
