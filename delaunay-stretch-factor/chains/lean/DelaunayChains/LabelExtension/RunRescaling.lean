import DelaunayChains.LabelExtension.MainRun
import DelaunayChains.LabelExtension.RunLabelSpeed

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

namespace PositiveRun

variable (R : PositiveRun) {s : ℝ}

def height (s : ℝ) : ℝ := (R.disk s).radius * R.t s

theorem height_pos (hs : s ∈ Icc R.a R.g) : 0 < R.height s :=
  mul_pos (R.disk s).radius_pos (lt_trans (by norm_num) (R.strip s hs).1)

theorem hasDerivWithinAt_height (hs : s ∈ Icc R.a R.g) :
    HasDerivWithinAt R.height (-(R.disk s).radius) (Icc R.a R.g) s := by
  simpa only [height, neg_mul, neg_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using! (R.hasDerivWithinAt_chord_length hs).div_const 2

theorem long_eq (hs : s ∈ Icc R.a R.g) :
    R.site .long s = R.site .short s - (2 * R.height s) • tangent s := by
  rw [height, ← R.site_sub hs, sub_sub_cancel]

end PositiveRun

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b s c : ℝ}

private theorem eq_start_of_zero {f : ℝ → E}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) (hs : s ∈ Icc a b) :
    f s = f a :=
  constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) s hs

private theorem scaled_increment {f g : ℝ → E}
    (hd : ∀ t ∈ Icc a b, ∃ v, HasDerivWithinAt f (c • v) (Icc a b) t ∧
      HasDerivWithinAt g v (Icc a b) t) (hs : s ∈ Icc a b) :
    f s = f a + c • (g s - g a) := by
  rw [smul_sub, ← add_sub_assoc, add_sub_right_comm, ← sub_eq_iff_eq_add]
  refine eq_start_of_zero (f := fun x => f x - c • g x) ?_ hs
  intro x hx
  obtain ⟨v, hf, hg⟩ := hd x hx
  exact (hf.fun_sub (hg.fun_const_smul c)).congr_deriv (sub_self _)

end

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) (P : UnitPeriod N) {s : ℝ}

theorem outgoing_subset : Icc P.U.a P.U.g ⊆ Icc M.run.a M.run.g := by
  refine Icc_subset_Icc ?_ (P.anchored.finish.trans M.anchored.finish.symm).le
  rw [M.start]
  linarith only [N.hH_bounds.1, (P.anchored.shape_U P.start).2]

theorem outgoing_profile : EqOn P.U.t M.run.t (Icc P.U.a P.U.g) :=
  P.anchored.profile.trans (M.anchored.profile.mono (M.outgoing_subset P)).symm

def outgoingScale : ℝ := sin (N.wfun N.q_star) / M.run.height P.U.a

theorem outgoingScale_pos : 0 < M.outgoingScale P := by
  have hj := left_mem_Icc.mpr P.U.ordered.le
  rw [outgoingScale, ← P.start_chord.1]
  exact div_pos (P.U.height_pos hj) (M.run.height_pos (M.outgoing_subset P hj))

theorem outgoing_height (hs : s ∈ Icc P.U.a P.U.g) :
    P.U.height s = M.outgoingScale P * M.run.height s := by
  have hd (x : ℝ) (hx : x ∈ Icc P.U.a P.U.g) :
      HasDerivWithinAt (fun t => P.U.height t / M.run.height t) 0 (Icc P.U.a P.U.g) x := by
    have hm := M.outgoing_subset P hx
    refine ((P.U.hasDerivWithinAt_height hx).fun_div
      ((M.run.hasDerivWithinAt_height hm).mono (M.outgoing_subset P))
      (M.run.height_pos hm).ne').congr_deriv ?_
    rw [PositiveRun.height, PositiveRun.height, M.outgoing_profile P hx]
    ring
  rw [← div_eq_iff (M.run.height_pos (M.outgoing_subset P hs)).ne', eq_start_of_zero hd hs,
    outgoingScale, show P.U.height P.U.a = _ from P.start_chord.1]

theorem outgoing_radius (hs : s ∈ Icc P.U.a P.U.g) :
    (P.U.disk s).radius = M.outgoingScale P * (M.run.disk s).radius := by
  have ht : 0 < P.U.t s := lt_trans (by norm_num) (P.U.strip s hs).1
  apply mul_right_cancel₀ ht.ne'
  rw [mul_assoc]
  change P.U.height s = _
  rw [M.outgoing_height P hs, M.outgoing_profile P hs]
  rfl

theorem outgoing_site (i : RunSite) (hs : s ∈ Icc P.U.a P.U.g) :
    conjPt (P.U.site i s) = normal (Switch.endAngle N) +
      M.outgoingScale P • conjPt (M.run.site i s - M.run.site .short P.U.a) := by
  have ha : P.U.site .short s = P.U.site .short P.U.a +
      M.outgoingScale P • (M.run.site .short s - M.run.site .short P.U.a) := by
    refine scaled_increment ?_ hs
    intro x hx
    refine ⟨_, ?_, (M.run.site_deriv .short x (M.outgoing_subset P hx)).mono
      (M.outgoing_subset P)⟩
    apply (P.U.site_deriv .short x hx).congr_deriv
    rw [RunSite.velocity, RunSite.velocity, M.outgoing_radius P hx, M.outgoing_profile P hx,
      mul_assoc, smul_smul]
  rw [← P.short_start, ← map_smul, ← map_add]
  apply congrArg conjPt
  cases i with
  | short => exact ha
  | long =>
    rw [P.U.long_eq hs, M.run.long_eq (M.outgoing_subset P hs), ha, M.outgoing_height P hs,
      sub_right_comm, mul_left_comm (2 : ℝ), ← smul_smul, add_sub_assoc, ← smul_sub]

theorem outgoing_along (F : M.run.ShortLabel (2 * N.H))
    (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) (i : RunSite)
    (hs : s ∈ Icc P.U.a P.U.g) :
    G.along i s = 2 * sin (N.wfun N.q_star) +
      M.outgoingScale P * (F.along i s - F.value P.U.a) := by
  have ha : G.value s = G.value P.U.a + M.outgoingScale P • (F.value s - F.value P.U.a) := by
    refine scaled_increment ?_ hs
    intro x hx
    refine ⟨_, ?_, (F.deriv x (M.outgoing_subset P hx)).mono (M.outgoing_subset P)⟩
    apply (G.deriv x hx).congr_deriv
    rw [smul_eq_mul, M.outgoing_radius P hx, M.outgoing_profile P hx, mul_assoc]
  rw [G.start, smul_eq_mul] at ha
  cases i with
  | short => exact ha
  | long =>
    change G.value s - 2 * P.U.height s =
      _ + M.outgoingScale P * (F.value s - 2 * M.run.height s - _)
    rw [ha, M.outgoing_height P hs]
    ring

end MainRun
end DelaunayChains.LabelExtension
