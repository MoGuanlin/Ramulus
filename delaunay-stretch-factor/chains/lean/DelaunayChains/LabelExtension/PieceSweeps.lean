import DelaunayChains.LabelExtension.LocalSweep
import DelaunayChains.LabelExtension.RunTangents
import DelaunayChains.LabelExtension.RunLabelSpeed
import DelaunayChains.LabelExtension.FiniteLabels

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set
open scoped InnerProductSpace

namespace PositiveRun

variable (R : PositiveRun) {s : ℝ}

theorem velocity_projection (i : RunSite) (hs : s ∈ Icc R.a R.g) :
    ⟪i.velocity s (arcsin (R.t s)) (R.disk s).radius, normal s⟫_ℝ =
      R.speed i s * sin (arcsin (R.t s)) := by
  cases i with
  | short =>
    rw [R.speed_short hs, RunSite.velocity, real_inner_smul_left, inner_neg_left,
      inner_tangent_normal, ← sin_neg, neg_sub, add_sub_cancel_left]
  | long =>
    rw [R.speed_long hs, RunSite.velocity, real_inner_smul_left, inner_tangent_normal,
      sub_sub_cancel]

theorem velocity_projection_pos (i : RunSite) (hs : s ∈ Icc R.a R.g) :
    0 < ⟪i.velocity s (arcsin (R.t s)) (R.disk s).radius, normal s⟫_ℝ := by
  obtain ⟨hl, hu⟩ := R.angle_bounds hs
  apply i.velocity_projection_pos (R.disk s).radius_pos _ hu
  rw [sub_self, abs_zero]
  exact lt_trans (by norm_num) hl

theorem sweepMotion :
    LocalSweep.Motion (R.site .short) (R.site .long) normal (Icc R.a R.g) where
  first := R.continuousOn_site .short
  second := R.continuousOn_site .long
  normal := continuous_normal.continuousOn
  unit s _ := norm_normal s
  orthogonal s hs := by
    rw [real_inner_comm, inner_sub_left, R.projection_eq .long hs, sub_self]
  ne s hs := by simp [R.site_eq_site_iff hs hs]
  velocity s hs :=
    ⟨_, _, R.site_deriv .short s hs, R.site_deriv .long s hs,
      Or.inl ⟨R.velocity_projection_pos .short hs, (R.velocity_projection_pos .long hs).le⟩⟩

end PositiveRun

private theorem fanMotion {a : Pt} {B v : ℝ → Pt} {S : Set ℝ}
    (φ : ℝ → ℝ) (hc : Continuous φ) (hd : ∀ s, HasDerivAt B (v s) s)
    (ho : ∀ s, ⟪normal (φ s), B s - a⟫_ℝ = 0)
    (hne : ∀ s ∈ S, a ≠ B s) (hp : ∀ s ∈ S, 0 < ⟪v s, normal (φ s)⟫_ℝ) :
    LocalSweep.Motion (fun _ => a) B (fun s => normal (φ s)) S where
  first := continuousOn_const
  second s _ := (hd s).continuousAt.continuousWithinAt
  normal := (continuous_normal.comp hc).continuousOn
  unit _ _ := norm_normal _
  orthogonal s _ := ho s
  ne := hne
  velocity s hs :=
    ⟨0, v s, hasDerivWithinAt_const s S a, (hd s).hasDerivWithinAt,
      Or.inr ⟨(inner_zero_left _).ge, hp s hs⟩⟩

namespace Central

def sweepNormal (s : ℝ) : Pt := normal (-(s / 2))

theorem hasDerivAt_point (s : ℝ) : HasDerivAt point (normal (-s)) s := by
  exact ((hasDerivAt_tangent _).scomp s (hasDerivAt_id' s).fun_neg).congr_deriv
    (by rw [neg_smul, one_smul, neg_neg])

theorem spoke_orthogonal (s : ℝ) : ⟪sweepNormal s, point s - apex⟫_ℝ = 0 := by
  have ha : apex = -tangent 0 := by
    ext i
    fin_cases i <;> simp [apex, tangent]
  rw [sweepNormal, point, ha, real_inner_comm, inner_sub_left, inner_neg_left,
    inner_tangent_normal, inner_tangent_normal, sub_zero, sin_neg, neg_neg,
    show -(s / 2) - -s = s / 2 by ring, sub_self]

theorem velocity_projection (s : ℝ) :
    ⟪normal (-s), sweepNormal s⟫_ℝ = cos (s / 2) := by
  rw [sweepNormal, inner_normal_normal, show -s - -(s / 2) = -(s / 2) by ring, cos_neg]

variable (N : LimitFigureBounds)

theorem velocity_projection_pos {s : ℝ} (hs : s ∈ Icc (-(2 * N.H)) (2 * N.H)) :
    0 < ⟪normal (-s), sweepNormal s⟫_ℝ := by
  rw [velocity_projection]
  apply cos_pos_of_mem_Ioo
  constructor <;> linarith only [hs.1, hs.2, angle_lt N, pi_pos]

theorem sweepMotion :
    LocalSweep.Motion (fun _ => apex) point sweepNormal (Icc (-(2 * N.H)) (2 * N.H)) :=
  fanMotion (fun s => -(s / 2)) (by fun_prop) hasDerivAt_point spoke_orthogonal
    (fun s hs he => apex_notMem_arc N ⟨s, hs, he.symm⟩) (fun _ => velocity_projection_pos N)

theorem sweepNormal_right : sweepNormal (2 * N.H) = normal (-N.H) := by
  rw [sweepNormal, mul_div_cancel_left₀ _ two_ne_zero]

theorem sweepNormal_left : sweepNormal (-(2 * N.H)) = normal N.H := by
  rw [sweepNormal, neg_div, neg_neg, mul_div_cancel_left₀ _ two_ne_zero]

end Central

namespace Switch

variable (N : LimitFigureBounds)

def sweepNormal (θ : ℝ) : Pt := normal ((N.g_star + N.q_star + θ) / 2)

theorem spoke (θ : ℝ) :
    apex N - normal θ = (2 * sin ((N.g_star + N.q_star - θ) / 2)) •
      tangent ((N.g_star + N.q_star + θ) / 2) := by
  rw [apex, ← normal_chord]
  congr 2 <;> ring

theorem spoke_orthogonal (θ : ℝ) :
    ⟪sweepNormal N θ, normal θ - apex N⟫_ℝ = 0 := by
  rw [← neg_sub, spoke, sweepNormal, real_inner_comm, inner_neg_left, real_inner_smul_left,
    inner_tangent_normal, sub_self, sin_zero, mul_zero, neg_zero]

theorem velocity_projection (θ : ℝ) :
    ⟪tangent θ, sweepNormal N θ⟫_ℝ = sin ((N.g_star + N.q_star - θ) / 2) := by
  rw [sweepNormal, inner_tangent_normal]
  congr 1
  ring

variable {θ : ℝ}

theorem velocity_projection_pos (hθ : θ ∈ Icc (startAngle N) (endAngle N)) :
    0 < ⟪tangent θ, sweepNormal N θ⟫_ℝ := by
  have hw : 293 / 10000 < N.wfun N.q_star ∧ N.wfun N.q_star < 294 / 10000 :=
    N.hstrip_w _ N.hrootA.2.1
  have hl := (angle_bounds N).1.1.trans_le hθ.1
  have hu := (angle_bounds N).2.2
  have he := hθ.2
  unfold endAngle at he hu
  rw [velocity_projection]
  exact sin_pos_of_pos_of_lt_pi (by linarith only [he, hw.1])
    (by linarith only [hl, hu, hw.2, one_le_pi_div_two])

theorem apex_ne_normal (hθ : θ ∈ Icc (startAngle N) (endAngle N)) :
    apex N ≠ normal θ := by
  have hp := velocity_projection_pos N hθ
  rw [velocity_projection] at hp
  rw [← sub_ne_zero, spoke]
  exact smul_ne_zero (mul_pos zero_lt_two hp).ne'
    (norm_ne_zero_iff.mp ((norm_tangent _).trans_ne one_ne_zero))

theorem sweepMotion :
    LocalSweep.Motion (fun _ => apex N) normal (sweepNormal N) (Icc (startAngle N) (endAngle N)) :=
  fanMotion (fun θ => (N.g_star + N.q_star + θ) / 2) (by fun_prop) hasDerivAt_normal
    (spoke_orthogonal N) (fun _ => apex_ne_normal N) (fun _ => velocity_projection_pos N)

theorem sweepNormal_start : sweepNormal N (startAngle N) = normal N.g_star := by
  rw [sweepNormal, startAngle]
  congr 1
  ring

theorem sweepNormal_end : sweepNormal N (endAngle N) = normal (u N) := by
  rw [sweepNormal, endAngle, u]
  congr 1
  ring

end Switch
end DelaunayChains.LabelExtension
