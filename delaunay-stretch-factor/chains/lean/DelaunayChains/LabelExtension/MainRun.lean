import DelaunayChains.LabelExtension.CentralFan
import DelaunayChains.LabelExtension.IncomingFrame

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set
open scoped InnerProductSpace

theorem Switch.sin_q_pos (N : LimitFigureBounds) : 0 < sin N.q_star := by
  have hq : |N.q_star - q0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.2
  rw [abs_le, q0_center] at hq
  exact sin_pos_of_pos_of_lt_pi (by linarith only [hq.1])
    (by linarith only [hq.2, one_le_pi_div_two])

theorem PositiveRun.inFrame_projection (M : PositiveRun) (O : Pt) {R : ℝ} (hr : 0 < R)
    (i : RunSite) (s : ℝ) (X : Pt) :
    ⟪R⁻¹ • (X - O) - (M.inFrame O hr).site i s, normal s⟫_ℝ =
      R⁻¹ * ⟪X - M.site i s, normal s⟫_ℝ := by
  simp only [inFrame, ← smul_sub, sub_sub_sub_cancel_right, real_inner_smul_left]

structure MainRun (N : LimitFigureBounds) where
  run : PositiveRun
  anchored : run.Anchored N
  start : run.a = -N.H
  short_start : run.site .short run.a = Central.endpoint N
  start_height : (run.disk run.a).radius * run.t run.a = N.H

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N)

theorem long_start : M.run.site .long M.run.a = Central.apex := by
  have hc := M.run.site_sub (left_mem_Icc.mpr M.run.ordered.le)
  rw [M.short_start, M.start_height, congrArg tangent M.start, ← Central.chord] at hc
  exact sub_right_inj.mp hc

theorem start_radius : (M.run.disk M.run.a).radius = N.H / M.run.t M.run.a := by
  have ht : 0 < M.run.t M.run.a := lt_trans (by norm_num)
    (M.run.strip _ (left_mem_Icc.mpr M.run.ordered.le)).1
  exact (eq_div_iff ht.ne').mpr M.start_height

def scale : ℝ := (M.run.disk M.run.g).radius * M.run.t M.run.g / sin N.q_star

theorem scale_pos : 0 < M.scale := by
  have ht : 0 < M.run.t M.run.g := lt_trans (by norm_num)
    (M.run.strip _ (right_mem_Icc.mpr M.run.ordered.le)).1
  exact div_pos (mul_pos (M.run.disk M.run.g).radius_pos ht) (Switch.sin_q_pos N)

def origin : Pt := M.run.site .short M.run.g - M.scale • Switch.apex N

def place (z : Pt) : Pt := M.origin + M.scale • z

theorem unplace_place (z : Pt) : M.scale⁻¹ • (M.place z - M.origin) = z := by
  rw [place, add_sub_cancel_left, inv_smul_smul₀ M.scale_pos.ne']

theorem short_end : M.run.site .short M.run.g = M.place (Switch.apex N) := by
  rw [place, origin, sub_add_cancel]

theorem long_end : M.run.site .long M.run.g = M.place (normal (Switch.startAngle N)) := by
  have hc := M.run.site_sub (right_mem_Icc.mpr M.run.ordered.le)
  refine sub_right_inj.mp (hc.trans ?_)
  rw [M.short_end, place, place, add_sub_add_left_eq_sub, ← smul_sub, Switch.apex,
    Switch.startAngle, normal_chord, smul_smul, mul_left_comm M.scale, scale,
    div_mul_cancel₀ _ (Switch.sin_q_pos N).ne', congrArg tangent M.anchored.finish]

theorem incoming : (M.run.inFrame M.origin M.scale_pos).Incoming N :=
  M.anchored.incoming_of_join M.scale_pos M.short_end M.long_end

end MainRun
end DelaunayChains.LabelExtension
