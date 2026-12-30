module

public import DelaunayChains.SaturatedGates.SlideProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Side
open scoped Real

theorem sub_sin_mul_cos_pos {ω : ℝ} (hω : ω ∈ Set.Ioo 0 π) :
    0 < ω - Real.sin ω * Real.cos ω := by
  have hd (x : ℝ) : HasDerivAt (fun t => t - Real.sin t * Real.cos t)
      (2 * Real.sin x ^ 2) x := by
    refine ((hasDerivAt_id' x).fun_sub
      ((Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x))).congr_deriv ?_
    linear_combination -(Real.sin_sq_add_cos_sq x)
  have hm : StrictMonoOn (fun x => x - Real.sin x * Real.cos x) (Set.Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    exact mul_pos two_pos (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hx))
  simpa using hm (Set.left_mem_Icc.mpr Real.pi_pos.le) (Set.Ioo_subset_Icc_self hω) hω.1

theorem slide_gap_div {p ω θ R : ℝ} (hc : Real.cos p < 0) (hs : 0 < Real.sin ω)
    (hθ : θ = p + ω) (hR : R = ω * Real.cos p / Real.sin ω) :
    (ω * (R - Real.cos θ) - (-Real.cos p) * (Real.sin ω - ω * Real.cos ω)) / (-Real.cos p) =
      Real.sin p / (-Real.cos p) * ω * Real.sin ω + 2 * ω * Real.cos ω -
        ω ^ 2 / Real.sin ω - Real.sin ω := by
  rw [hθ, Real.cos_add, hR]
  field_simp [hc.ne]
  ring

theorem slide_tan_lower_pos {ω : ℝ} (hω : ω ∈ Set.Ioo 0 π) (hc : 0 < Real.cos ω) :
    0 < Real.tan ω * ω * Real.sin ω + 2 * ω * Real.cos ω -
      ω ^ 2 / Real.sin ω - Real.sin ω := by
  have hs := Real.sin_pos_of_mem_Ioo hω
  calc
    0 < (Real.sin ω - ω * Real.cos ω) * (ω - Real.sin ω * Real.cos ω) /
        (Real.sin ω * Real.cos ω) :=
      div_pos (mul_pos (sin_sub_mul_cos_pos hω) (sub_sin_mul_cos_pos hω)) (mul_pos hs hc)
    _ = _ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp
      linear_combination -ω * Real.sin ω * Real.sin_sq_add_cos_sq ω

namespace Wedge

variable {n : ℕ} {C : DiskChain n} {l j : Fin n} (hw : Wedge C j.castSucc upper)
include hw

theorem slide_inequality (hl : l.succ = j.castSucc)
    (hs : deriv (slideF C l j) 0 = 0) (hR : slideRatio C j < 0) :
    let p := rightChordAngle C l
    let ω := slideOmega C l j 0
    (-Real.cos p) * (Real.sin ω - ω * Real.cos ω) <
      ω * (slideRatio C j - Real.cos (leftChordAngle C j)) := by
  intro p ω
  obtain ⟨hc, hω, hlt, ha⟩ := hw.slide_angles_of_neg hl hs hR
  have hturn := hw.slideOmega_mem hl
  have hsin := Real.sin_pos_of_mem_Ioo hturn
  have hcos : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans hω, hlt.trans ha⟩
  have ht : Real.tan ω < Real.sin p / (-Real.cos p) := by
    rw [← Real.sin_pi_sub p, ← Real.cos_pi_sub p, ← Real.tan_eq_sin_div_cos]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hω.le ha hlt
  apply sub_pos.mp
  apply (div_pos_iff_of_pos_right (neg_pos.mpr hc)).mp
  rw [slide_gap_div hc hsin (hw.slide_exit_angle hl) ((hw.slide_stationary_iff hl).mp hs)]
  refine (slide_tan_lower_pos hturn hcos).trans ?_
  rw [sub_lt_sub_iff_right, sub_lt_sub_iff_right, add_lt_add_iff_right,
    mul_lt_mul_iff_of_pos_right hsin, mul_lt_mul_iff_of_pos_right hω]
  exact ht

theorem slideF_scaled_second (hl : l.succ = j.castSucc) (hs : deriv (slideF C l j) 0 = 0) :
    let p := rightChordAngle C l
    let θ := leftChordAngle C j
    let ω := slideOmega C l j 0
    let R := slideRatio C j
    gateCenterDist C j / 2 * deriv (deriv (slideF C l j)) 0 =
      Real.sin p ^ 2 / (1 - R ^ 2) * (ω * (R - Real.cos θ)) -
        (-Real.cos p) * (Real.sin ω - ω * Real.cos ω) := by
  intro p θ ω R
  have hd := gateCenterDist_pos C j
  have hr := (C.disk j.castSucc).radius_pos
  rw [hw.slideF_second_of_stationary hl hs]
  calc
    _ = Real.sin p ^ 2 * ω * (gateCenterDist C j / (2 * (C.disk j.castSucc).radius)) -
        (-Real.cos p) * (Real.sin ω - ω * Real.cos ω) := by
      unfold p ω
      field_simp
      ring
    _ = _ := by rw [gateCenterDist_div_two_radius]; ring

theorem slideF_second_pos_of_neg (hl : l.succ = j.castSucc)
    (hs : deriv (slideF C l j) 0 = 0) (hR : slideRatio C j < 0) :
    0 < deriv (deriv (slideF C l j)) 0 := by
  have hi := hw.slide_inequality hl hs hR
  have hc := neg_pos.mpr (hw.slide_angles_of_neg hl hs hR).1
  have hp := (mul_pos hc (sin_sub_mul_cos_pos (hw.slideOmega_mem hl))).trans hi
  have hk := (one_le_div (one_sub_slideRatio_sq_pos C j)).mpr
    (hw.one_sub_slideRatio_sq_le hl hs)
  apply (mul_pos_iff_of_pos_left (half_pos (gateCenterDist_pos C j))).mp
  rw [hw.slideF_scaled_second hl hs, sub_pos]
  exact hi.trans_le (le_mul_of_one_le_left hp.le hk)

theorem slideF_second_pos_of_stationary (hl : l.succ = j.castSucc)
    (hs : deriv (slideF C l j) 0 = 0) : 0 < deriv (deriv (slideF C l j)) 0 := by
  rcases lt_or_ge (slideRatio C j) 0 with hR | hR
  · exact hw.slideF_second_pos_of_neg hl hs hR
  · exact hw.slideF_second_pos_of_nonneg hl hs hR

end Wedge

end DelaunayChains.SaturatedGates
