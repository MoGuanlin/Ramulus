import DelaunayChains.LimitFigure.ArmLoss
import DelaunayChains.LimitFigure.PlacedSpeeds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set Filter
open scoped Topology

noncomputable section

def RunState.ofSite (h : ℝ) (s : ℂ × ℝ) : RunState := ⟨h, s.1.re, s.2⟩

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

def MState (x : ℝ) : RunState :=
  RunState.ofSite (p.M.h x) (p.M.A x, p.M.FA x)

def placedUState (l : ℕ) (x : ℝ) : RunState :=
  RunState.ofSite (p.scale l * p.U.h x) (p.placeSite l (p.AU x, p.U.FA x))

theorem MState_initial :
    p.MState (-fig.H) = ⟨fig.H, 2 * fig.H * sin fig.H, 2 * fig.H⟩ := by
  obtain ⟨hh, hA, hF⟩ := p.M_initial
  rw [MState, hh, hA, hF, RunState.ofSite, P_re]

theorem isRun_MState :
    IsRun p.C (-fig.H) p.g (fig.tFam p.C) (fun x => (p.MState x).h)
      (fun x => (p.MState x).X) (fun x => (p.MState x).F) :=
  p.isRun_M.scalar

theorem isRun_placedUState (l : ℕ) :
    IsRun p.C p.j p.g (fig.tFam p.C) (fun x => (p.placedUState l x).h)
      (fun x => (p.placedUState l x).X) (fun x => (p.placedUState l x).F) := by
  change IsRun p.C p.j p.g p.U.t (fun x => p.scale l * p.U.h x)
    (fun x => (p.place l (p.AU x)).re) (fun x => p.placeLabel l (p.U.FA x))
  have hX : (fun x => (p.place l (p.AU x)).re) =
      fun x => (p.place l p.E).re + p.scale l * ((p.U.A x).re - p.E.re) := by
    funext x
    exact sub_eq_iff_eq_add'.mp (p.place_re_sub l (p.AU x) p.E)
  rw [hX]
  have S := p.isRun_U.scalar
  refine ⟨S.continuous, S.control, fun x hx => ?_⟩
  have hd := S.flow x hx
  have hv : runSpeed (p.scale l * p.U.h x) (p.U.t x) =
      p.scale l * runSpeed (p.U.h x) (p.U.t x) := by
    rw [runSpeed, runSpeed, mul_div_assoc, mul_assoc]
  refine ⟨(hd.height.const_mul (p.scale l)).congr_deriv ?_,
    (((hd.horizontal.sub_const p.E.re).const_mul (p.scale l)).const_add
      (p.place l p.E).re).congr_deriv ?_,
    (p.hasDerivWithinAt_placeLabel l hd.label).congr_deriv hv.symm⟩
  · rw [mul_neg, mul_div_assoc]
  · rw [hv, mul_assoc]

theorem switch_at_apex (l : ℕ) :
    switchState fig (p.g, p.q)
      (RunState.ofSite (p.scale l * sin p.q) (p.placeSite l (p.E, 0))) =
      p.placedUState l p.j := by
  have hh : rho_ratio fig.wfun p.q * (p.scale l * sin p.q) = p.scale l * sin p.w := by
    rw [mul_left_comm, rho_ratio, div_mul_cancel₀ _ p.sin_q_pos.ne']
    rfl
  have hX := p.place_re_sub l p.Df p.E
  rw [p.Df_re_sub_E_re, ← mul_assoc, mul_left_comm (p.scale l) 2] at hX
  have hF := p.placeLabel_sub l (2 * sin p.w) 0
  rw [sub_zero, mul_left_comm (p.scale l) 2] at hF
  rw [placedUState, p.U_initial.1, (p.U_start_join l).1, p.switchLabel_end]
  simp only [switchState, RunState.ofSite, placeSite, hh]
  exact RunState.ext rfl (sub_eq_iff_eq_add'.mp hX).symm (sub_eq_iff_eq_add'.mp hF).symm

theorem M_switch :
    switchState fig (p.g, p.q) (p.MState p.g) = p.placedUState 0 p.j := by
  rw [MState, p.M_join.1, ← p.R_mul_sin, ← p.scale_zero, p.switch_at_apex]

theorem U_switch (l : ℕ) :
    switchState fig (p.g, p.q) (p.placedUState l p.g) = p.placedUState (l + 1) p.j := by
  rw [placedUState, (p.U_join l).1, ← p.κ_mul_sin, ← mul_assoc, ← p.scale_succ,
    p.switch_at_apex]

abbrev repeatedArg (n : ℕ) : ℝ := armArg fig (fun _ => (p.g, p.q)) n

def repeatedRun : ℕ → ℝ → RunState
  | 0 => p.MState
  | l + 1 => p.placedUState l

abbrev repeatedStart (n : ℕ) : RunState := p.repeatedRun n (p.repeatedArg n)

theorem repeatedArg_lt_g (n : ℕ) : p.repeatedArg n < p.g := by
  cases n with
  | zero => exact p.order.1.trans p.order.2
  | succ l => exact p.order.2

theorem repeated_subset_anchor (n : ℕ) : Icc (p.repeatedArg n) p.g ⊆ J_anchor fig.H := by
  cases n with
  | zero => exact p.M_subset_anchor
  | succ l => exact p.U_subset_M.trans p.M_subset_anchor

theorem isRun_repeatedRun (n : ℕ) :
    IsRun p.C (p.repeatedArg n) p.g (fig.tFam p.C) (fun x => (p.repeatedRun n x).h)
      (fun x => (p.repeatedRun n x).X) (fun x => (p.repeatedRun n x).F) := by
  cases n with
  | zero => exact p.isRun_MState
  | succ l => exact p.isRun_placedUState l

theorem repeatedRun_pos (n : ℕ) {x : ℝ} (hx : x ∈ Icc (p.repeatedArg n) p.g) :
    0 < (p.repeatedRun n x).h := by
  cases n with
  | zero => exact p.isRun_M.positive x hx
  | succ l => exact mul_pos (p.scale_pos l) (p.isRun_U.positive x hx)

theorem repeatedStart_zero :
    p.repeatedStart 0 = ⟨fig.H, 2 * fig.H * sin fig.H, 2 * fig.H⟩ :=
  p.MState_initial

theorem repeatedStart_succ (n : ℕ) :
    p.repeatedStart (n + 1) = switchState fig (p.g, p.q) (p.repeatedRun n p.g) := by
  cases n with
  | zero => exact p.M_switch.symm
  | succ l => exact (p.U_switch l).symm

theorem repeatedRun_eq_runFlow (n : ℕ) {x : ℝ} (hx : x ∈ Icc (p.repeatedArg n) p.g) :
    p.repeatedRun n x = runFlow (p.repeatedArg n) (fig.tFam p.C) (p.repeatedStart n) x :=
  (p.isRun_repeatedRun n).eq_runFlow hx

theorem tendsto_repeatedStart :
    Tendsto (fun n => (p.repeatedStart n).h) atTop (𝓝 0) ∧
    Tendsto (fun n => (p.repeatedStart n).XF) atTop (𝓝 (p.T.re, p.L)) := by
  constructor <;> apply (tendsto_add_atTop_iff_nat 1).mp
  · have hh := p.tendsto_scale.mul_const (p.U.h p.j)
    rw [zero_mul] at hh
    exact hh
  · have hs := p.tendsto_placeSite (p.AU p.j, p.U.FA p.j)
    exact ((Complex.continuous_re.tendsto p.T).comp hs.fst_nhds).prodMk_nhds hs.snd_nhds

theorem tendsto_repeatedRun {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc (p.repeatedArg n) p.g) :
    Tendsto (fun n => (p.repeatedRun n (x n)).h) atTop (𝓝 0) ∧
    Tendsto (fun n => (p.repeatedRun n (x n)).X) atTop (𝓝 p.T.re) ∧
    Tendsto (fun n => (p.repeatedRun n (x n)).F) atTop (𝓝 p.L) := by
  obtain ⟨hh, hs⟩ := p.tendsto_repeatedStart
  have ha (n : ℕ) := left_mem_Icc.mpr (p.repeatedArg_lt_g n).le
  have hp (n : ℕ) := p.repeatedRun_pos n (ha n)
  have hXF : Tendsto (fun n => (p.repeatedRun n (x n)).XF) atTop (𝓝 (p.T.re, p.L)) := by
    refine hs.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh)
    have S := p.isRun_repeatedRun n
    have hX := (S.increments (hp n) (ha n) (hx n) (hx n).1).1
    have hF := S.label_sub_lt_height (hp n) fig (p.repeated_subset_anchor n) (hx n)
    rw [dist_comm]
    exact (RunState.dist_XF_eq hX).trans_le hF.le
  refine ⟨squeeze_zero (fun n => (p.repeatedRun_pos n (hx n)).le) (fun n => ?_) hh,
    hXF.fst_nhds, hXF.snd_nhds⟩
  exact ((p.isRun_repeatedRun n).height_strictAntiOn (hp n)).antitoneOn (ha n) (hx n) (hx n).1

variable (fig : LimitFigureBounds)

theorem stationary_start_eq (n : ℕ) :
    (stationary fig).repeatedStart n = (Arm.stationary fig).start n := by
  let p := stationary fig
  let A := Arm.stationary fig
  change p.repeatedStart n = A.start n
  induction n with
  | zero => exact p.repeatedStart_zero
  | succ n ih =>
    rw [p.repeatedStart_succ, p.repeatedRun_eq_runFlow n (right_mem_Icc.mpr
      (p.repeatedArg_lt_g n).le), ih, A.start_succ]
    rfl

theorem stationary_run_eq (n : ℕ) :
    EqOn ((stationary fig).repeatedRun n) ((Arm.stationary fig).run n)
      (Icc ((Arm.stationary fig).a n) ((Arm.stationary fig).g n)) := by
  intro x hx
  rw [(stationary fig).repeatedRun_eq_runFlow n hx, stationary_start_eq]
  rfl

theorem stationary_limits :
    (Arm.stationary fig).Xlim = (stationary fig).T.re ∧
    (Arm.stationary fig).Flim = (stationary fig).L := by
  have hs := (stationary fig).tendsto_repeatedStart.2
  simp only [stationary_start_eq] at hs
  exact ⟨tendsto_nhds_unique (Arm.stationary fig).tendsto_start_X hs.fst_nhds,
    tendsto_nhds_unique (Arm.stationary fig).tendsto_start_F hs.snd_nhds⟩

end RunTemplates

end

end DelaunayChains.LimitFigure
