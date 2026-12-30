module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Set Real
open scoped InnerProductSpace

def normal (x : ℝ) : Pt := !₂[cos x, sin x]

def tangent (x : ℝ) : Pt := !₂[-sin x, cos x]

theorem inner_normal_normal (x s : ℝ) : ⟪normal x, normal s⟫_ℝ = cos (x - s) := by
  simp [normal, PiLp.inner_apply, Fin.sum_univ_two, cos_sub]
  ring

theorem inner_tangent_normal (x s : ℝ) : ⟪tangent x, normal s⟫_ℝ = sin (s - x) := by
  simp [normal, tangent, PiLp.inner_apply, Fin.sum_univ_two, sin_sub]
  ring

theorem norm_normal (x : ℝ) : ‖normal x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    inner_normal_normal, sub_self, cos_zero, one_pow]

theorem norm_tangent (x : ℝ) : ‖tangent x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  simp [tangent, Fin.sum_univ_two, sin_sq_add_cos_sq]

inductive RunSite
  | short
  | long

def RunSite.angle : RunSite → ℝ → ℝ → ℝ
  | .short, x, p => x + p
  | .long, x, p => x - p

def RunSite.velocity : RunSite → ℝ → ℝ → ℝ → Pt
  | .short, x, p, r => (r * (1 / cos p - 1)) • -tangent (x + p)
  | .long, x, p, r => (r * (1 / cos p + 1)) • tangent (x - p)

theorem RunSite.velocity_projection_pos (i : RunSite) {x p r s : ℝ}
    (hr : 0 < r) (hxs : |x - s| < p) (hp : p < π / 2) :
    0 < ⟪i.velocity x p r, normal s⟫_ℝ := by
  have hp₀ := (abs_nonneg _).trans_lt hxs
  have hc : 0 < cos p := cos_pos_of_mem_Ioo ⟨by linarith, hp⟩
  have hc' : cos p < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hp.le hp₀
  obtain ⟨hl, hu⟩ := abs_lt.mp hxs
  cases i with
  | short =>
    rw [velocity, real_inner_smul_left, inner_neg_left, inner_tangent_normal, ← sin_neg,
      show -(s - (x + p)) = p + x - s by ring]
    exact mul_pos (mul_pos hr (sub_pos.mpr (one_lt_one_div hc hc')))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  | long =>
    rw [velocity, real_inner_smul_left, inner_tangent_normal,
      show s - (x - p) = p + s - x by ring]
    exact mul_pos (mul_pos hr (add_pos (one_div_pos.mpr hc) zero_lt_one))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

structure PositiveRun where
  a : ℝ
  g : ℝ
  ordered : a < g
  span : g - a ≤ 456 / 1000
  t : ℝ → ℝ
  strip : ∀ x ∈ Icc a g, 56 / 100 < t x ∧ t x < 88 / 100
  disk : ℝ → Disk
  site : RunSite → ℝ → Pt
  rate : ℝ → ℝ
  rate_pos : ∀ x ∈ Icc a g, 0 < rate x
  radial : ∀ (i : RunSite) x, x ∈ Icc a g →
    site i x - (disk x).center = (disk x).radius • normal (i.angle x (arcsin (t x)))
  site_deriv : ∀ (i : RunSite) x, x ∈ Icc a g →
    HasDerivWithinAt (site i) (i.velocity x (arcsin (t x)) (disk x).radius) (Icc a g) x
  center_deriv : ∀ x ∈ Icc a g,
    HasDerivWithinAt (fun s => (disk s).center) (rate x • normal x) (Icc a g) x
  radius_deriv : ∀ x ∈ Icc a g,
    HasDerivWithinAt (fun s => (disk s).radius) (-rate x * cos (arcsin (t x))) (Icc a g) x

namespace PositiveRun

variable (R : PositiveRun) (i : RunSite) {x s : ℝ}

theorem sin_angle (hx : x ∈ Icc R.a R.g) : sin (arcsin (R.t x)) = R.t x := by
  obtain ⟨hl, hu⟩ := R.strip x hx
  exact sin_arcsin (by linarith) (by linarith)

theorem angle_bounds (hx : x ∈ Icc R.a R.g) :
    56 / 100 < arcsin (R.t x) ∧ arcsin (R.t x) < π / 2 := by
  obtain ⟨hl, hu⟩ := R.strip x hx
  have h := sin_le (arcsin_nonneg.mpr (by linarith : 0 ≤ R.t x))
  rw [R.sin_angle hx] at h
  exact ⟨hl.trans_le h, arcsin_lt_pi_div_two.mpr (by linarith)⟩

theorem site_mem_circle (hx : x ∈ Icc R.a R.g) : R.site i x ∈ (R.disk x).circle := by
  rw [Disk.mem_circle, dist_eq_norm, R.radial i x hx, norm_smul, norm_normal,
    mul_one, Real.norm_of_nonneg (R.disk x).radius_pos.le]

theorem radial_projection (hx : x ∈ Icc R.a R.g) :
    ⟪R.site i x - (R.disk x).center, normal x⟫_ℝ =
      (R.disk x).radius * cos (arcsin (R.t x)) := by
  rw [R.radial i x hx, real_inner_smul_left, inner_normal_normal]
  cases i <;> simp [RunSite.angle, sub_eq_add_neg, add_right_comm]

theorem projection_eq (hx : x ∈ Icc R.a R.g) :
    ⟪R.site i x, normal x⟫_ℝ = ⟪R.site .short x, normal x⟫_ℝ := by
  have h := (R.radial_projection i hx).trans (R.radial_projection .short hx).symm
  rwa [inner_sub_left, inner_sub_left, sub_left_inj] at h

theorem site_sub (hx : x ∈ Icc R.a R.g) :
    R.site .short x - R.site .long x = (2 * ((R.disk x).radius * R.t x)) • tangent x := by
  rw [← sub_sub_sub_cancel_right _ _ (R.disk x).center, R.radial .short x hx,
    R.radial .long x hx]
  ext k
  fin_cases k <;>
    simp [RunSite.angle, normal, tangent, cos_add, cos_sub, sin_add, sin_sub, R.sin_angle hx] <;>
    ring

theorem site_dist (hx : x ∈ Icc R.a R.g) :
    dist (R.site .short x) (R.site .long x) = 2 * ((R.disk x).radius * R.t x) := by
  have ht : 0 < R.t x := lt_trans (by norm_num) (R.strip x hx).1
  rw [dist_eq_norm, R.site_sub hx, norm_smul, norm_tangent, mul_one,
    Real.norm_of_nonneg (mul_pos zero_lt_two (mul_pos (R.disk x).radius_pos ht)).le]

theorem projection_strictMonoOn (hs : s ∈ Icc R.a R.g) :
    StrictMonoOn (fun x => ⟪R.site i x, normal s⟫_ℝ) (Icc R.a R.g) := by
  have hd (x : ℝ) (hx : x ∈ Icc R.a R.g) :
      HasDerivWithinAt (fun y => ⟪R.site i y, normal s⟫_ℝ)
        ⟪i.velocity x (arcsin (R.t x)) (R.disk x).radius, normal s⟫_ℝ (Icc R.a R.g) x := by
    simpa only [inner_zero_right, zero_add] using
      (R.site_deriv i x hx).inner ℝ (hasDerivWithinAt_const x (Icc R.a R.g) (normal s))
  refine strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x hx => (hd x hx).continuousWithinAt) fun x hx => ?_
  have hmem := interior_subset hx
  rw [((hd x hmem).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
  obtain ⟨hl, hu⟩ := R.angle_bounds hmem
  apply i.velocity_projection_pos (R.disk x).radius_pos _ hu
  exact abs_lt.mpr (by constructor <;> linarith [hmem.1, hmem.2, hs.1, hs.2, R.span])

end PositiveRun
end DelaunayChains.LabelExtension
