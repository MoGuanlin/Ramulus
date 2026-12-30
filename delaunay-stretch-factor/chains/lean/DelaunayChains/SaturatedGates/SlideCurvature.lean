module

public import DelaunayChains.SaturatedGates.SlideDerivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Side
open scoped Real

theorem sin_sub_mul_cos_pos {ω : ℝ} (hω : ω ∈ Set.Ioo 0 π) :
    0 < Real.sin ω - ω * Real.cos ω := by
  have hd (x : ℝ) : HasDerivAt (fun t => Real.sin t - t * Real.cos t)
      (x * Real.sin x) x := by
    refine ((Real.hasDerivAt_sin x).fun_sub
      ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x))).congr_deriv ?_
    ring
  have hm : StrictMonoOn (fun x => Real.sin x - x * Real.cos x) (Set.Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    exact mul_pos hx.1 (Real.sin_pos_of_mem_Ioo hx)
  simpa using hm (Set.left_mem_Icc.mpr Real.pi_pos.le) (Set.Ioo_subset_Icc_self hω) hω.1

namespace Wedge

variable {n : ℕ} {C : DiskChain n} {l j : Fin n} (hw : Wedge C j.castSucc upper)
include hw

theorem eventually_deriv_slideF (hl : l.succ = j.castSucc) :
    let ρ := fun t => (slideDisk C l t).radius
    let ω := slideOmega C l j
    deriv (slideF C l j) =ᶠ[𝓝 0] fun t =>
      deriv ρ t * ω t + (ρ t - (C.disk j.succ).radius) * deriv ω t := by
  filter_upwards [hw.eventually_hasDerivAt_slideOmega hl] with t ht
  have hr := (hasDerivAt_slideRadius C l t).differentiableAt.hasDerivAt
  exact ((hr.sub_const (C.disk j.succ).radius).fun_mul ht.differentiableAt.hasDerivAt).deriv

theorem slideF_derivatives (hl : l.succ = j.castSucc) :
    let p := rightChordAngle C l
    let ω := slideOmega C l j 0
    let r := (C.disk j.castSucc).radius
    let d := gateCenterDist C j
    let R := slideRatio C j
    HasDerivAt (slideF C l j) (ω * Real.cos p - R * Real.sin ω) 0 ∧
      HasDerivAt (deriv (slideF C l j))
        (ω * Real.sin p ^ 2 / r + 2 * (Real.cos p - R * Real.cos ω) * Real.sin ω / d) 0 := by
  obtain ⟨hr, hrr⟩ := slideRadius_derivatives C l
  obtain ⟨hv, ha⟩ := hw.slideOmega_derivatives hl
  have hΔ := hr.sub_const (C.disk j.succ).radius
  constructor
  · refine (hΔ.fun_mul hv).congr_deriv ?_
    rw [slideDisk_zero, hl, slideRatio]
    ring
  · have h₂ := (hrr.fun_mul hv).fun_add (hΔ.fun_mul ha)
    refine (h₂.congr_of_eventuallyEq (hw.eventually_deriv_slideF hl)).congr_deriv ?_
    rw [hr.deriv, hv.deriv, slideDisk_zero, hl, slideRatio]
    ring

theorem slide_stationary_iff (hl : l.succ = j.castSucc) :
    let ω := slideOmega C l j 0
    deriv (slideF C l j) 0 = 0 ↔
      slideRatio C j = ω * Real.cos (rightChordAngle C l) / Real.sin ω := by
  intro ω
  rw [(hw.slideF_derivatives hl).1.deriv, sub_eq_zero,
    eq_div_iff (Real.sin_pos_of_mem_Ioo (hw.slideOmega_mem hl)).ne', eq_comm]

theorem slideF_second_of_stationary (hl : l.succ = j.castSucc)
    (hs : deriv (slideF C l j) 0 = 0) :
    let p := rightChordAngle C l
    let ω := slideOmega C l j 0
    let r := (C.disk j.castSucc).radius
    let d := gateCenterDist C j
    deriv (deriv (slideF C l j)) 0 =
      Real.sin p ^ 2 / r * ω + 2 * Real.cos p / d * (Real.sin ω - ω * Real.cos ω) := by
  intro p ω r d
  have he := (eq_div_iff (Real.sin_pos_of_mem_Ioo (hw.slideOmega_mem hl)).ne').mp
    ((hw.slide_stationary_iff hl).mp hs)
  rw [(hw.slideF_derivatives hl).2.deriv]
  calc
    _ = Real.sin p ^ 2 / r * ω + 2 / d *
        (Real.cos p * Real.sin ω - slideRatio C j * Real.sin ω * Real.cos ω) := by ring
    _ = _ := by rw [he]; ring

theorem slideF_second_pos_of_nonneg (hl : l.succ = j.castSucc)
    (hs : deriv (slideF C l j) 0 = 0) (hR : 0 ≤ slideRatio C j) :
    0 < deriv (deriv (slideF C l j)) 0 := by
  have hω := hw.slideOmega_mem hl
  have hp := Real.sin_pos_of_mem_Ioo (rightChordAngle_mem C l)
  rw [(hw.slide_stationary_iff hl).mp hs, le_div_iff₀ (Real.sin_pos_of_mem_Ioo hω),
    zero_mul, mul_nonneg_iff_of_pos_left hω.1] at hR
  rw [hw.slideF_second_of_stationary hl hs]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (div_pos (sq_pos_of_pos hp) (C.disk j.castSucc).radius_pos) hω.1)
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hR) (gateCenterDist_pos C j).le)
      (sin_sub_mul_cos_pos hω).le)

end Wedge
end DelaunayChains.SaturatedGates
