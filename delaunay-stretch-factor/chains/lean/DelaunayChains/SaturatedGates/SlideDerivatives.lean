module

public import DelaunayChains.SaturatedGates.SlideCompetitor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Side
open scoped Real

variable {n : ℕ} (C : DiskChain n) (l j : Fin n)

def gateCenterDist : ℝ := dist (C.disk j.castSucc).center (C.disk j.succ).center

theorem gateCenterDist_pos : 0 < gateCenterDist C j :=
  dist_pos.mpr (gate_transverse C j).centers_ne

def slideRatio : ℝ :=
  ((C.disk j.succ).radius - (C.disk j.castSucc).radius) / gateCenterDist C j

theorem abs_slideRatio_lt_one : |slideRatio C j| < 1 := by
  have hd := gateCenterDist_pos C j
  rw [slideRatio, abs_div, abs_of_pos hd, div_lt_one hd, abs_sub_comm]
  exact (gate_transverse C j).1

theorem hasDerivAt_slideRadius (t : ℝ) :
    HasDerivAt (fun s => (slideDisk C l s).radius)
      (((C.disk l.succ).radius * Real.cos (rightChordAngle C l) + t) /
        (slideDisk C l t).radius) t := by
  let r := (C.disk l.succ).radius
  let p := rightChordAngle C l
  have hd : HasDerivAt (fun s => (slideDisk C l s).radius ^ 2)
      (2 * (r * Real.cos p + t)) t := by
    simp_rw [slideDisk_radius_sq]
    simpa using (((hasDerivAt_id' t).const_add (r * Real.cos p)).fun_pow 2).add_const
      ((r * Real.sin p) ^ 2)
  simpa only [Real.sqrt_sq (Disk.radius_pos _).le,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using hd.sqrt (pow_ne_zero 2 (slideDisk C l t).radius_pos.ne')

theorem slideRadius_derivatives :
    let r := (C.disk l.succ).radius
    let p := rightChordAngle C l
    let ρ := fun t => (slideDisk C l t).radius
    HasDerivAt ρ (Real.cos p) 0 ∧ HasDerivAt (deriv ρ) (Real.sin p ^ 2 / r) 0 := by
  have hr := (C.disk l.succ).radius_pos
  have hv := hasDerivAt_slideRadius C l 0
  rw [add_zero, slideDisk_zero, mul_div_cancel_left₀ _ hr.ne'] at hv
  refine ⟨hv, ?_⟩
  rw [funext fun s => (hasDerivAt_slideRadius C l s).deriv]
  have hx := (hasDerivAt_id' (0 : ℝ)).const_add
    ((C.disk l.succ).radius * Real.cos (rightChordAngle C l))
  refine (hx.fun_div hv (slideDisk C l 0).radius_pos.ne').congr_deriv ?_
  rw [slideDisk_zero, Real.sin_sq]
  field_simp
  ring

private theorem center_step_components (u v : Pt) (φ t : ℝ) :
    let w := u + t • unitDirection φ
    dist w v * Real.cos (centerAngle w v - φ) =
      dist u v * Real.cos (centerAngle u v - φ) - t ∧
    dist w v * Real.sin (centerAngle w v - φ) =
      dist u v * Real.sin (centerAngle u v - φ) := by
  intro w
  have step (z : Pt) : dist z v • unitDirection (centerAngle z v) = v - z :=
    (sub_eq_iff_eq_add'.mpr (center_step z v)).symm
  have he : dist w v • unitDirection (centerAngle w v) =
      dist u v • unitDirection (centerAngle u v) - t • unitDirection φ := by
    rw [step, step, sub_sub]
  have hx : dist w v * Real.cos (centerAngle w v) =
      dist u v * Real.cos (centerAngle u v) - t * Real.cos φ := congrArg x he
  have hy : dist w v * Real.sin (centerAngle w v) =
      dist u v * Real.sin (centerAngle u v) - t * Real.sin φ := congrArg y he
  simp only [Real.cos_sub, Real.sin_sub]
  constructor
  · linear_combination Real.cos φ * hx + Real.sin φ * hy - t * Real.cos_sq_add_sin_sq φ
  · linear_combination Real.cos φ * hy - Real.sin φ * hx

variable {C l j}

theorem slide_center_components (hl : l.succ = j.castSucc) (t : ℝ) :
    let d := gateCenterDist C j
    let ω := slideOmega C l j 0
    let D := dist (slideDisk C l t).center (C.disk j.succ).center
    D * Real.cos (slideOmega C l j t) = d * Real.cos ω - t ∧
      D * Real.sin (slideOmega C l j t) = d * Real.sin ω := by
  rw [slideOmega_zero hl]
  simp only [slideOmega, slideAngle, slideDisk_center, hl, gate_normal]
  exact center_step_components _ _ _ _

private theorem hasDerivAt_upper_angle (X : ℝ) {Y : ℝ} (hy : 0 < Y) (t : ℝ) :
    HasDerivAt (fun s => π / 2 - Real.arctan ((X - s) / Y))
      (Y / ((X - t) ^ 2 + Y ^ 2)) t := by
  have hd := (((hasDerivAt_id' t).const_sub X).div_const Y).arctan.const_sub (π / 2)
  refine hd.congr_deriv ?_
  have hp := add_pos_of_nonneg_of_pos (sq_nonneg (X - t)) (sq_pos_of_pos hy)
  field_simp
  ring

namespace Wedge

variable (hw : Wedge C j.castSucc upper)
include hw

theorem slideOmega_mem (hl : l.succ = j.castSucc) :
    slideOmega C l j 0 ∈ Set.Ioo 0 π := by
  rw [slideOmega_zero hl, ← hw.angle_eq_normalAngle_sub hl rfl]
  exact hw.angle_mem

theorem slide_height_pos (hl : l.succ = j.castSucc) :
    0 < gateCenterDist C j * Real.sin (slideOmega C l j 0) :=
  mul_pos (gateCenterDist_pos C j) (Real.sin_pos_of_mem_Ioo (hw.slideOmega_mem hl))

theorem eventually_slideOmega_eq (hl : l.succ = j.castSucc) :
    let d := gateCenterDist C j
    let ω := slideOmega C l j 0
    slideOmega C l j =ᶠ[𝓝 0] fun t =>
      π / 2 - Real.arctan ((d * Real.cos ω - t) / (d * Real.sin ω)) := by
  have hc : ContinuousAt (slideOmega C l j) 0 := by
    rw [ContinuousAt, slideOmega_zero hl]
    exact (tendsto_slideAngle hl).sub_const (normalAngle C l)
  filter_upwards [hc.eventually (isOpen_Ioo.eventually_mem (hw.slideOmega_mem hl))] with t ht
  obtain ⟨hx, hy⟩ := slide_center_components (C := C) hl t
  have hd := left_ne_zero_of_mul (hy.trans_ne (hw.slide_height_pos hl).ne')
  have he : Real.cos (slideOmega C l j t) / Real.sin (slideOmega C l j t) =
      Real.tan (π / 2 - slideOmega C l j t) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [← hx, ← hy, mul_div_mul_left _ _ hd, he,
    Real.arctan_tan (by linarith only [ht.2]) (by linarith only [ht.1]), sub_sub_cancel]

theorem eventually_hasDerivAt_slideOmega (hl : l.succ = j.castSucc) :
    let d := gateCenterDist C j
    let ω := slideOmega C l j 0
    ∀ᶠ t in 𝓝 0, HasDerivAt (slideOmega C l j)
      (d * Real.sin ω / ((d * Real.cos ω - t) ^ 2 + (d * Real.sin ω) ^ 2)) t := by
  filter_upwards [(hw.eventually_slideOmega_eq hl).eventuallyEq_nhds] with t he
  exact (hasDerivAt_upper_angle _ (hw.slide_height_pos hl) t).congr_of_eventuallyEq he

theorem slideOmega_derivatives (hl : l.succ = j.castSucc) :
    let d := gateCenterDist C j
    let ω := slideOmega C l j 0
    HasDerivAt (slideOmega C l j) (Real.sin ω / d) 0 ∧
      HasDerivAt (deriv (slideOmega C l j)) (2 * Real.sin ω * Real.cos ω / d ^ 2) 0 := by
  intro d ω
  let X := d * Real.cos ω
  let Y := d * Real.sin ω
  have hd : 0 < d := gateCenterDist_pos C j
  have hs : (X - 0) ^ 2 + Y ^ 2 = d ^ 2 := by
    unfold X Y
    rw [sub_zero, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hv := hw.eventually_hasDerivAt_slideOmega hl
  constructor
  · refine hv.self_of_nhds.congr_deriv ?_
    change Y / ((X - 0) ^ 2 + Y ^ 2) = _
    rw [hs, sq, mul_div_mul_left _ _ hd.ne']
  · have he : deriv (slideOmega C l j) =ᶠ[𝓝 0] fun t => Y / ((X - t) ^ 2 + Y ^ 2) :=
      hv.mono fun _ h => h.deriv
    have hq : HasDerivAt (fun t => (X - t) ^ 2 + Y ^ 2) (-(2 * X)) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_sub X).fun_pow 2).add_const (Y ^ 2)
    have hn : (X - 0) ^ 2 + Y ^ 2 ≠ 0 := hs.trans_ne (pow_ne_zero 2 hd.ne')
    have ha := (hasDerivAt_const (0 : ℝ) Y).fun_div hq hn
    refine (ha.congr_of_eventuallyEq he).congr_deriv ?_
    rw [hs]
    unfold X Y
    field_simp
    ring

end Wedge
end DelaunayChains.SaturatedGates
