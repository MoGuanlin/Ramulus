import DelaunayChains.LabelExtension.FirstFlow
import DelaunayChains.LabelExtension.RunRescaling
import DelaunayChains.LabelExtension.RunTangents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Module

noncomputable section

namespace DelaunayChains.LabelExtension.FirstTrajectory

open ODEModel Real Set

variable {N : LimitFigureBounds} (M : FirstTrajectory N) {s : ℝ}

local notation "J" => Icc (-N.H) N.g_star

section Derivatives

local notation "t" => N.tFam N.C_star
local notation "d" => odeRHS N.C_star s (t s)

def radius (x : ℝ) : ℝ := M.h x / t x

def rate (x : ℝ) : ℝ :=
  M.radius x * (1 + odeRHS N.C_star x (t x)) / (t x * ell (t x))

def Y (x : ℝ) : Pt := M.A x - (2 * M.h x) • tangent x

def center (x : ℝ) : Pt := M.A x - M.radius x • normal (x + arcsin (t x))

theorem radius_pos (hs : s ∈ J) : 0 < M.radius s :=
  div_pos (M.h_pos hs) (profile_mem N hs).1

theorem radius_mul (hs : s ∈ J) : M.radius s * t s = M.h s :=
  div_mul_cancel₀ _ (profile_mem N hs).1.ne'

theorem rate_pos (hs : s ∈ J) : 0 < M.rate s := by
  have hd : -78 / 100 < d := (N.hstrip_t _ N.hrootA.1 s (subset_anchor N hs)).2.2.1
  exact div_pos (mul_pos (M.radius_pos hs) (by linarith only [hd]))
    (mul_pos (profile_mem N hs).1 (ell_pos N hs))

theorem alpha_deriv (hs : s ∈ J) :
    HasDerivWithinAt (fun x => x + arcsin (t x)) (1 + d / ell (t s)) J s := by
  obtain ⟨hl, hu⟩ := profile_mem N hs
  have hp := (hasDerivAt_arcsin (x := t s) (by linarith) hu.ne).comp_hasDerivWithinAt s
    (profile_deriv N s hs)
  rw [one_div_mul_eq_div] at hp
  exact (hasDerivAt_id' s).hasDerivWithinAt.fun_add hp

theorem radius_deriv (hs : s ∈ J) :
    HasDerivWithinAt M.radius (-M.rate s * ell (t s)) J s := by
  refine ((M.h_deriv s hs).fun_div (profile_deriv N s hs)
    (profile_mem N hs).1.ne').congr_deriv ?_
  calc
    _ = -M.radius s * (1 + d) / t s := by
      rw [neg_mul, div_mul_cancel₀ _ (profile_mem N hs).1.ne', radius]
      ring
    _ = _ := by
      rw [rate, div_mul_eq_div_div, neg_mul, neg_mul, div_mul_cancel₀ _ (ell_pos N hs).ne',
        neg_div]

private theorem sin_p (hs : s ∈ J) : sin (arcsin (t s)) = t s :=
  sin_arcsin (by linarith only [(profile_mem N hs).1]) (profile_mem N hs).2.le

theorem radial (hs : s ∈ J) :
    M.A s - M.center s = M.radius s • normal (s + arcsin (t s)) ∧
    M.Y s - M.center s = M.radius s • normal (s - arcsin (t s)) := by
  refine ⟨sub_sub_cancel .., ?_⟩
  rw [Y, center, sub_sub_sub_cancel_left, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add,
    ← smul_sub, normal_chord, sin_p hs, smul_smul, mul_left_comm, M.radius_mul hs]

private theorem long_velocity (x p r : ℝ) (hc : cos p ≠ 0) :
    (r * (1 / cos p - 1)) • -tangent (x + p) -
      ((2 * (r * sin p)) • -normal x + (2 * -r) • tangent x) =
    (r * (1 / cos p + 1)) • tangent (x - p) := by
  ext k
  fin_cases k <;> simp [tangent, normal, sin_add, cos_add, sin_sub, cos_sub] <;>
    field_simp <;> ring

theorem Y_deriv (hs : s ∈ J) :
    HasDerivWithinAt M.Y ((M.radius s * (1 / ell (t s) + 1)) • tangent (s - arcsin (t s)))
      J s := by
  have hgap := ((M.h_deriv s hs).const_mul 2).fun_smul
    (hasDerivAt_tangent s).hasDerivWithinAt
  refine ((M.A_deriv s hs).fun_sub hgap).congr_deriv ?_
  have hc : cos (arcsin (t s)) ≠ 0 := by rw [cos_arcsin]; exact (ell_pos N hs).ne'
  simpa only [sin_p hs, M.radius_mul hs, cos_arcsin] using!
    long_velocity s (arcsin (t s)) (M.radius s) hc

theorem center_deriv (hs : s ∈ J) :
    HasDerivWithinAt M.center (M.rate s • normal s) J s := by
  have hn := (hasDerivAt_normal _).scomp_hasDerivWithinAt s (alpha_deriv hs)
  refine ((M.A_deriv s hs).fun_sub ((M.radius_deriv hs).fun_smul hn)).congr_deriv ?_
  have hv : speed N M.h s + M.radius s * (1 + d / ell (t s)) = M.rate s * t s := by
    rw [rate, mul_comm (t s), div_mul_eq_div_div, div_mul_cancel₀ _ (profile_mem N hs).1.ne',
      speed, radius]
    ring
  have he := normal_add (s + arcsin (t s)) (-arcsin (t s))
  rw [add_neg_cancel_right, cos_neg, sin_neg, sin_p hs, cos_arcsin, neg_smul,
    ← sub_eq_add_neg] at he
  calc
    _ = (M.rate s * ell (t s)) • normal (s + arcsin (t s)) -
        (speed N M.h s + M.radius s * (1 + d / ell (t s))) • tangent (s + arcsin (t s)) := by
      rw [Function.comp_apply]
      module
    _ = _ := by rw [hv, ← smul_smul, ← smul_smul, ← smul_sub, ell, ← he]

end Derivatives

def disk (x : ℝ) : Disk :=
  if hx : x ∈ J then ⟨M.center x, M.radius x, M.radius_pos hx⟩ else unitDisk

theorem disk_center (hs : s ∈ J) : (M.disk s).center = M.center s := by
  rw [disk, dite_eq_left hs]

theorem disk_radius (hs : s ∈ J) : (M.disk s).radius = M.radius s := by
  rw [disk, dite_eq_left hs]

def site : RunSite → ℝ → Pt
  | .short => M.A
  | .long => M.Y

def run : PositiveRun where
  a := -N.H
  g := N.g_star
  ordered := (times N).1
  span := (times N).2.le
  t := N.tFam N.C_star
  strip x hx := by
    have ht := N.hstrip_t _ N.hrootA.1 x (subset_anchor N hx)
    exact ⟨ht.1, ht.2.1⟩
  disk := M.disk
  site := M.site
  rate := M.rate
  rate_pos _ hx := M.rate_pos hx
  radial i x hx := by
    rw [M.disk_center hx, M.disk_radius hx]
    cases i
    · exact (M.radial hx).1
    · exact (M.radial hx).2
  site_deriv i x hx := by
    rw [M.disk_radius hx]
    cases i <;> rw [RunSite.velocity, cos_arcsin]
    · exact M.A_deriv x hx
    · exact M.Y_deriv hx
  center_deriv x hx :=
    (M.center_deriv hx).congr_of_mem (fun _ hu => M.disk_center hu) hx
  radius_deriv x hx := by
    rw [cos_arcsin]
    exact (M.radius_deriv hx).congr_of_mem (fun _ hu => M.disk_radius hu) hx

def mainRun : MainRun N where
  run := M.run
  anchored := ⟨rfl, eqOn_refl ..⟩
  start := rfl
  short_start := M.A_start
  start_height := by
    have ha := left_mem_Icc.mpr (times N).1.le
    change (M.disk (-N.H)).radius * N.tFam N.C_star (-N.H) = N.H
    rw [M.disk_radius ha, M.radius_mul ha, M.h_start]

def shortLabel : M.mainRun.run.ShortLabel (2 * N.H) where
  value := M.F
  start := M.F_start
  deriv x hx := by
    change HasDerivWithinAt M.F
      ((M.disk x).radius * (1 / cos (arcsin (N.tFam N.C_star x)) - 1)) J x
    rw [M.disk_radius hx, cos_arcsin]
    exact M.F_deriv x hx

theorem mainRun_height (hs : s ∈ J) : M.mainRun.run.height s = M.h s := by
  change (M.disk s).radius * N.tFam N.C_star s = _
  rw [M.disk_radius hs, M.radius_mul hs]

theorem mainRun_disk (hs : s ∈ J) :
    (M.mainRun.run.disk s).radius = M.h s / N.tFam N.C_star s ∧
    (M.mainRun.run.disk s).center =
      M.A s - (M.h s / N.tFam N.C_star s) • normal (s + arcsin (N.tFam N.C_star s)) :=
  ⟨M.disk_radius hs, M.disk_center hs⟩

theorem mainRun_short (s : ℝ) :
    M.mainRun.run.site .short s = M.A s ∧ M.shortLabel.along .short s = M.F s :=
  ⟨rfl, rfl⟩

theorem mainRun_long (hs : s ∈ J) :
    M.mainRun.run.site .long s = M.A s - (2 * M.h s) • tangent s ∧
    M.shortLabel.along .long s = M.F s - 2 * M.h s := by
  refine ⟨rfl, ?_⟩
  change M.F s - 2 * M.mainRun.run.height s = _
  rw [M.mainRun_height hs]

theorem onSites (hs : s ∈ J) :
    M.shortLabel.onSites.val (M.A s) = M.F s ∧
    M.shortLabel.onSites.val (M.Y s) = M.F s - 2 * M.h s :=
  ⟨M.shortLabel.onSites_site .short hs,
    (M.shortLabel.onSites_site .long hs).trans (M.mainRun_long hs).2⟩

variable (R : MainRun N) (F : R.run.ShortLabel (2 * N.H))

private theorem radius_from_run (hs : s ∈ Icc R.run.a R.run.g) :
    R.run.height s / N.tFam N.C_star s = (R.run.disk s).radius := by
  have ht : 0 < R.run.t s := lt_trans (by norm_num) (R.run.strip s hs).1
  rw [← R.anchored.profile hs, PositiveRun.height, mul_div_cancel_right₀ _ ht.ne']

def ofMainRun : FirstTrajectory N where
  h := R.run.height
  A := R.run.site .short
  F := F.value
  h_start := by rw [← R.start]; exact R.start_height
  A_start := by rw [← R.start]; exact R.short_start
  F_start := by rw [← R.start]; exact F.start
  h_deriv x hx := by
    rw [← R.start, ← R.anchored.finish] at hx ⊢
    rw [radius_from_run R hx]
    exact R.run.hasDerivWithinAt_height hx
  A_deriv x hx := by
    rw [← R.start, ← R.anchored.finish] at hx ⊢
    rw [speed, radius_from_run R hx, ← R.anchored.profile hx, ell, ← cos_arcsin]
    exact R.run.site_deriv .short x hx
  F_deriv x hx := by
    rw [← R.start, ← R.anchored.finish] at hx ⊢
    rw [speed, radius_from_run R hx, ← R.anchored.profile hx, ell, ← cos_arcsin]
    exact F.deriv x hx

theorem eqOn_mainRun :
    EqOn R.run.height M.h J ∧ EqOn (R.run.site .short) M.A J ∧ EqOn F.value M.F J :=
  (ofMainRun R F).unique M

end DelaunayChains.LabelExtension.FirstTrajectory
