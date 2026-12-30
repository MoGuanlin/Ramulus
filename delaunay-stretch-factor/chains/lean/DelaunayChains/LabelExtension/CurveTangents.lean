import DelaunayChains.LabelExtension.CurveMotion
import DelaunayChains.LabelExtension.RunTangents
import DelaunayChains.LabelExtension.NormalizedCurves

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set

variable {N : LimitFigureBounds} {s : ℝ}

theorem hasDerivAt_curveParam (a b s : ℝ) :
    HasDerivAt (curveParam a b) (b - a) s :=
  (((hasDerivAt_id' s).const_mul (b - a)).const_add a).congr_deriv (mul_one _)

namespace PositiveRun

variable (R : PositiveRun)

def normalizedTangent (i : RunSite) : ℝ → Pt := R.forward i ∘ curveParam R.a R.g

def normalizedSpeed (i : RunSite) (s : ℝ) : ℝ :=
  (R.g - R.a) * R.speed i (curveParam R.a R.g s)

theorem site_deriv_forward (i : RunSite) (hs : s ∈ Icc R.a R.g) :
    HasDerivWithinAt (R.site i) (R.speed i s • R.forward i s) (Icc R.a R.g) s := by
  apply (R.site_deriv i s hs).congr_deriv
  cases i
  · rw [R.speed_short hs]; rfl
  · rw [R.speed_long hs]; rfl

namespace Anchored

variable {R} (h : R.Anchored N) (ha : -N.H ≤ R.a)
include h ha

theorem angle_deriv (i : RunSite) (hs : s ∈ Icc R.a R.g) :
    ∃ w, HasDerivWithinAt (R.angle i) w (Icc R.a R.g) s ∧ (R.g - R.a) * |w| < 2 := by
  have hg : |N.g_star - g0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.1
  have hsub : Icc R.a R.g ⊆ J_anchor N.H :=
    Icc_subset_Icc ha (by linarith only [h.finish, (abs_le.mp hg).2])
  have ht := (N.hrootA.2.2.1.1 s (hsub hs)).2.2.2
  obtain ⟨_, _, hl, hu, _⟩ := N.hstrip_t _ N.hrootA.1 s (hsub hs)
  exact R.angle_deriv i hs ((ht.mono hsub).congr_of_mem h.profile hs)
    (abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩)

theorem normalizedMotion {b : ℝ} (F : R.ShortLabel b) (i : RunSite) :
    CurveMotion (R.site i ∘ curveParam R.a R.g) (F.along i ∘ curveParam R.a R.g)
      (R.normalizedTangent i) (R.normalizedSpeed i) := by
  intro s hs
  have hm : MapsTo (curveParam R.a R.g) (Icc 0 1) (Icc R.a R.g) :=
    fun _ ht => curveParam_mem R.ordered ht
  have hp := (hasDerivAt_curveParam R.a R.g s).hasDerivWithinAt (s := Icc 0 1)
  have hx := hm hs
  have hspan := sub_pos.mpr R.ordered
  refine ⟨mul_pos hspan (R.speed_pos i hx), R.norm_forward i _,
    ((R.site_deriv_forward i hx).scomp s hp hm).congr_deriv (smul_smul ..),
    (F.hasDerivWithinAt_along i hx).scomp s hp hm, ?_⟩
  obtain ⟨w, hw, hw'⟩ := h.angle_deriv ha i hx
  have hv := (hasDerivAt_tangent _).scomp_hasDerivWithinAt s (hw.scomp s hp hm)
  have hn (t : ℝ) : ‖((R.g - R.a) • w) • -normal t‖ ≤ 2 := by
    rw [norm_smul, norm_neg, norm_normal, mul_one, norm_smul, Real.norm_of_nonneg hspan.le,
      Real.norm_eq_abs]
    exact hw'.le
  cases i
  · exact ⟨_, hv.fun_neg, (norm_neg _).trans_le (hn _)⟩
  · exact ⟨_, hv, hn _⟩

end Anchored
end PositiveRun

namespace Central

theorem rightMotion (N : LimitFigureBounds) :
    CurveMotion (point ∘ curveParam 0 (2 * N.H)) (curveParam 0 (2 * N.H))
      (fun s => normal (-(curveParam 0 (2 * N.H) s))) (fun _ => 2 * N.H) := by
  intro s _
  have ha := hasDerivAt_curveParam 0 (2 * N.H) s
  rw [sub_zero] at ha
  have hp := mul_pos zero_lt_two N.hH_root.1
  refine ⟨hp, norm_normal _, ?_, ha.hasDerivWithinAt, ?_⟩
  · exact ((hasDerivAt_tangent _).scomp s ha.fun_neg).hasDerivWithinAt.congr_deriv
      (by rw [neg_smul, smul_neg, neg_neg])
  · refine ⟨_, ((hasDerivAt_normal _).scomp s ha.fun_neg).hasDerivWithinAt, ?_⟩
    rw [norm_smul, norm_neg, norm_tangent, mul_one, Real.norm_of_nonneg hp.le]
    linarith only [N.hH_root.2.1]

end Central

namespace Switch

theorem arcMotion (N : LimitFigureBounds) :
    let p := curveParam (startAngle N) (endAngle N)
    CurveMotion (normal ∘ p) (arcLabel N ∘ p) (tangent ∘ p)
      (fun _ => endAngle N - startAngle N) := by
  intro p s _
  have ha := hasDerivAt_curveParam (startAngle N) (endAngle N) s
  have hp := sub_pos.mpr (start_lt_end N)
  refine ⟨hp, norm_tangent _, ((hasDerivAt_normal _).scomp s ha).hasDerivWithinAt,
    ((ha.sub_const (startAngle N)).sub_const (2 * sin N.q_star)).hasDerivWithinAt, ?_⟩
  refine ⟨_, ((hasDerivAt_tangent _).scomp s ha).hasDerivWithinAt, ?_⟩
  rw [norm_smul, norm_neg, norm_normal, mul_one, Real.norm_of_nonneg hp.le]
  linarith only [(angle_bounds N).1.1, (angle_bounds N).2.2]

end Switch

namespace UnitPeriod

variable (P : UnitPeriod N)

def curveTangent : Fin 3 → ℝ → Pt :=
  ![tangent ∘ curveParam (Switch.startAngle N) (Switch.endAngle N),
    conjPt ∘ P.U.normalizedTangent .short, conjPt ∘ P.U.normalizedTangent .long]

def curveSpeed : Fin 3 → ℝ → ℝ :=
  ![fun _ => Switch.endAngle N - Switch.startAngle N,
    P.U.normalizedSpeed .short, P.U.normalizedSpeed .long]

theorem curveMotion (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) (i : Fin 3) :
    CurveMotion (P.curvePoint i) (P.curveValue G i) (P.curveTangent i) (P.curveSpeed i) := by
  have ha : -N.H ≤ P.U.a := by linarith only [N.hH_bounds.1, (P.anchored.shape_U P.start).2]
  fin_cases i
  · exact Switch.arcMotion N
  · exact (P.anchored.normalizedMotion ha G .short).isometry conjPt
  · exact (P.anchored.normalizedMotion ha G .long).isometry conjPt

end UnitPeriod

namespace MainRun

variable (M : MainRun N) (P : UnitPeriod N)

def rootTangent : Fin 3 → ℝ → Pt :=
  ![fun s => normal (-(curveParam 0 (2 * N.H) s)),
    M.run.normalizedTangent .short, M.run.normalizedTangent .long]

def rootSpeed : Fin 3 → ℝ → ℝ :=
  ![fun _ => 2 * N.H, M.run.normalizedSpeed .short, M.run.normalizedSpeed .long]

theorem rootMotion (F : M.run.ShortLabel (2 * N.H)) (i : Fin 3) :
    CurveMotion (M.rootPoint i) (M.rootValue F i) (M.rootTangent i) (M.rootSpeed i) := by
  fin_cases i
  · exact Central.rightMotion N
  · exact M.anchored.normalizedMotion M.start.ge F .short
  · exact M.anchored.normalizedMotion M.start.ge F .long

theorem outgoing_tangent (i : RunSite) (hs : s ∈ Icc (0 : ℝ) 1) :
    P.curveTangent i.curveIndex s =
      conjPt (M.run.forward i (curveParam (j_arg N.wfun N.g_star N.q_star) N.g_star s)) := by
  rw [← P.start, ← P.anchored.finish]
  have ht := M.outgoing_profile P (curveParam_mem P.U.ordered hs)
  have he : P.curveTangent i.curveIndex s =
      conjPt (P.U.forward i (curveParam P.U.a P.U.g s)) := by cases i <;> rfl
  rw [he]
  cases i <;> simp only [PositiveRun.forward, Function.comp_apply, PositiveRun.angle, ht]

def curveTangent : BoundaryCurve → ℝ → Pt
  | (none, i) => M.rootTangent i
  | (some l, i) => (conjPt ^ l.val) ∘ P.curveTangent i

def curveSpeed (κ : ℝ) : BoundaryCurve → ℝ → ℝ
  | (none, i) => M.rootSpeed i
  | (some l, i) => fun s => M.scale * κ ^ l.val * P.curveSpeed i s

theorem curveTangent_level (l : Fin 4) (i : Fin 3) (s : ℝ) :
    M.curveTangent P (some l, i) s =
      if l.val % 2 = 1 then conjPt (P.curveTangent i s) else P.curveTangent i s :=
  conjPt_pow_apply _ _

theorem curveMotion {P : UnitPeriod N} (F : M.run.ShortLabel (2 * N.H))
    (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) (τ : Pt) {κ : ℝ} (hκ : 0 < κ)
    (c : BoundaryCurve) :
    CurveMotion (M.curvePoint P τ κ c) (M.curveValue F G κ c)
      (M.curveTangent P c) (M.curveSpeed P κ c) := by
  rcases c with ⟨_ | l, i⟩
  · exact M.rootMotion F i
  · rw [funext (M.curvePoint_level P τ κ l i)]
    exact (P.curveMotion G i).similarity (conjPt ^ l.val) (mul_pos M.scale_pos (pow_pos hκ _))
      (M.place τ) τ (M.tipLabel F G κ) (P.tipLabel G κ)

end MainRun
end DelaunayChains.LabelExtension
