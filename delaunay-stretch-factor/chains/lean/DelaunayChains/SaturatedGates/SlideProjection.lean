module

public import DelaunayChains.SaturatedGates.SlideCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Side
open scoped Real RealInnerProductSpace

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

theorem slide_apex_projection :
    let O := C.disk j.castSucc
    let Q := C.disk j.succ
    let X := ⟪C.pos (.gate j upper) - O.center, unitDirection (normalAngle C j)⟫
    X = chordOffset O Q ∧ X = -(O.radius * Real.cos (leftChordAngle C j)) := by
  have hperp (φ : ℝ) : ⟪unitDirection (φ + π / 2), unitDirection φ⟫ = 0 := by
    simp [unitDirection, PiLp.inner_apply, Fin.sum_univ_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  have h := gateCoordinates_left C j
  dsimp only
  rw [(gate_endpoints C j).1, h.center, gate_normal, add_sub_add_left_eq_sub,
    inner_sub_left, real_inner_smul_left, hperp, real_inner_smul_self_left,
    norm_unitDirection, mul_zero, mul_one, mul_one, zero_sub, neg_neg,
    leftChordAngle, h.cos_eq, neg_neg]
  exact ⟨rfl, rfl⟩

theorem slide_radius_sq :
    let r := (C.disk j.castSucc).radius
    let r' := (C.disk j.succ).radius
    let d := gateCenterDist C j
    (r + slideRatio C j * d) ^ 2 = r' ^ 2 ∧
      r' ^ 2 = r ^ 2 + d ^ 2 + 2 * r * d * Real.cos (leftChordAngle C j) := by
  constructor
  · rw [slideRatio, div_mul_cancel₀ _ (gateCenterDist_pos C j).ne', add_comm, sub_add_cancel]
  · obtain ⟨hx, hc⟩ := slide_apex_projection C j
    rw [← (gateCoordinates_right C j).radius_sq, ← (gateCoordinates_left C j).radius_sq,
      ← hx, hc, gateCenterDist]
    ring

theorem one_sub_slideRatio_sq_pos : 0 < 1 - slideRatio C j ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_slideRatio_lt_one C j))

theorem gateCenterDist_div_two_radius :
    gateCenterDist C j / (2 * (C.disk j.castSucc).radius) =
      (slideRatio C j - Real.cos (leftChordAngle C j)) / (1 - slideRatio C j ^ 2) := by
  obtain ⟨h₁, h₂⟩ := slide_radius_sq C j
  apply (div_eq_div_iff (mul_pos two_pos (C.disk j.castSucc).radius_pos).ne'
    (one_sub_slideRatio_sq_pos C j).ne').mpr
  apply mul_left_cancel₀ (gateCenterDist_pos C j).ne'
  linear_combination -(h₁.trans h₂)

namespace Wedge

variable {C j} {l : Fin n} (hw : Wedge C j.castSucc upper)
include hw

theorem slide_exit_angle (hl : l.succ = j.castSucc) :
    leftChordAngle C j = rightChordAngle C l + slideOmega C l j 0 := by
  rw [slideOmega_zero hl, ← hw.chordAngle_sub_eq hl rfl, add_comm, sub_add_cancel]

theorem slide_angles_of_neg (hl : l.succ = j.castSucc)
    (hs : deriv (slideF C l j) 0 = 0) (hR : slideRatio C j < 0) :
    let p := rightChordAngle C l
    let ω := slideOmega C l j 0
    Real.cos p < 0 ∧ 0 < ω ∧ ω < π - p ∧ π - p < π / 2 := by
  have hω := hw.slideOmega_mem hl
  rw [(hw.slide_stationary_iff hl).mp hs, div_lt_iff₀ (Real.sin_pos_of_mem_Ioo hω),
    zero_mul] at hR
  have hc := neg_of_mul_neg_right hR hω.1.le
  refine ⟨hc, hω.1, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, add_comm, ← hw.slide_exit_angle hl]
    exact (leftChordAngle_mem C j).2
  · have hp := (rightChordAngle_mem C l).1
    apply lt_of_not_ge
    intro h
    exact hc.not_ge (Real.cos_nonneg_of_mem_Icc
      ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).le.trans hp.le, by linarith only [h]⟩)

theorem one_sub_slideRatio_sq_le (hl : l.succ = j.castSucc)
    (hs : deriv (slideF C l j) 0 = 0) :
    1 - slideRatio C j ^ 2 ≤ Real.sin (rightChordAngle C l) ^ 2 := by
  have hω := hw.slideOmega_mem hl
  have hsin := Real.sin_pos_of_mem_Ioo hω
  rw [Real.sin_sq, sub_le_sub_iff_left, (hw.slide_stationary_iff hl).mp hs,
    sq_le_sq, abs_div, abs_mul, abs_of_pos hω.1, abs_of_pos hsin, le_div_iff₀ hsin, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sin_le hω.1.le) (abs_nonneg _)

end Wedge
end DelaunayChains.SaturatedGates
