module

public import DelaunayStretch.Criticality.SlideStationarity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Real Set
open scoped Topology

namespace Wedge

variable {w β ξ : ℝ}

theorem K_mem_unit (hw : w ∈ Ioo 0 (π / 2)) : K w ∈ Ioo 0 1 := by
  have h : w ∈ Ioo 0 π := ⟨hw.1, hw.2.trans (half_lt_self pi_pos)⟩
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hw.1, hw.2⟩
  refine ⟨K_pos h, ?_⟩
  rw [K, cot_eq_cos_div_sin]
  exact sub_lt_self _ (mul_pos hw.1 (div_pos hc (sin_pos_of_mem_Ioo h)))

theorem K_lt_sq (hw : w ∈ Ioo 0 (π / 2)) : K w < w ^ 2 := by
  let g (x : ℝ) := x * cos x - (1 - x ^ 2) * sin x
  have hm : StrictMonoOn g (Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold g; fun_prop) ?_
    rw [interior_Icc]
    intro x hx
    have h := hasDerivAt_id' x
    have hd := (h.fun_mul (hasDerivAt_cos x)).fun_sub
      (((h.fun_pow 2).const_sub 1).fun_mul (hasDerivAt_sin x))
    have hg : HasDerivAt g (x * sin x + x ^ 2 * cos x) x := hd.congr_deriv (by ring)
    have hs := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self pi_pos))
    have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hx.1, hx.2⟩
    rw [hg.deriv]
    exact add_pos (mul_pos hx.1 hs) (mul_pos (sq_pos_of_pos hx.1) hc)
  have hp := hm (left_mem_Icc.mpr pi_div_two_pos.le) (Ioo_subset_Icc_self hw) hw.1
  have h : w ∈ Ioo 0 π := ⟨hw.1, hw.2.trans (half_lt_self pi_pos)⟩
  simp only [g, zero_mul, sin_zero, mul_zero, sub_zero] at hp
  rw [← mul_lt_mul_iff_left₀ (sin_pos_of_mem_Ioo h), K_mul_sin h]
  linarith only [hp]

theorem C₀_pos (hw : w ∈ Ioo 0 (π / 2)) : 0 < C₀ w :=
  mul_pos (sub_pos.mpr (K_mem_unit hw).2) (sub_pos.mpr (K_lt_sq hw))

theorem slideQuadratic_det_eq (w : ℝ) :
    A₀ w * C₀ w - B₀ w ^ 2 =
      (1 - K w) * (K w ^ 2 - 2 * K w + w ^ 2) * (K w ^ 2 - K w + w ^ 2) := by
  rw [A₀, B₀, C₀]
  ring

theorem K_sq_sub_two_mul_K_add_sq (hw : w ∈ Ioo 0 π) :
    K w ^ 2 - 2 * K w + w ^ 2 = w ^ 2 / sin w ^ 2 - 1 := by
  have hs := sin_pos_of_mem_Ioo hw
  have hc : 1 + cot w ^ 2 = 1 / sin w ^ 2 := by
    rw [cot_eq_cos_div_sin, div_pow, cos_sq']
    field_simp
    ring
  calc
    _ = w ^ 2 * (1 + cot w ^ 2) - 1 := by rw [K]; ring
    _ = _ := by rw [hc, mul_one_div]

theorem K_sq_sub_two_mul_K_add_sq_pos (hw : w ∈ Ioo 0 π) :
    0 < K w ^ 2 - 2 * K w + w ^ 2 := by
  have hs := sin_pos_of_mem_Ioo hw
  rw [K_sq_sub_two_mul_K_add_sq hw, sub_pos, one_lt_div (sq_pos_of_pos hs)]
  exact (sq_lt_sq₀ hs.le hw.1.le).mpr (sin_lt hw.1)

theorem slideQuadratic_det_pos (hw : w ∈ Ioo 0 (π / 2)) :
    0 < A₀ w * C₀ w - B₀ w ^ 2 := by
  have h : w ∈ Ioo 0 π := ⟨hw.1, hw.2.trans (half_lt_self pi_pos)⟩
  rw [slideQuadratic_det_eq]
  refine mul_pos (mul_pos (sub_pos.mpr (K_mem_unit hw).2)
    (K_sq_sub_two_mul_K_add_sq_pos h)) ?_
  linarith only [sq_nonneg (K w), K_lt_sq hw]

theorem A₀_pos (hw : w ∈ Ioo 0 (π / 2)) : 0 < A₀ w :=
  pos_of_mul_pos_left ((sq_nonneg _).trans_lt (sub_pos.mp (slideQuadratic_det_pos hw)))
    (C₀_pos hw).le

theorem A₀_mul_slideQuadratic (w c : ℝ) :
    A₀ w * slideQuadratic w c = (A₀ w * c + B₀ w) ^ 2 + (A₀ w * C₀ w - B₀ w ^ 2) := by
  rw [slideQuadratic]
  ring

theorem slideQuadratic_pos (hw : w ∈ Ioo 0 (π / 2)) (c : ℝ) :
    0 < slideQuadratic w c := by
  rw [← mul_pos_iff_of_pos_left (A₀_pos hw), A₀_mul_slideQuadratic]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (slideQuadratic_det_pos hw)

theorem two_lt_of_stationary_identity {v : ℝ} (hw : w ∈ Ioo 0 (π / 2))
    (hβ : β ∈ Ioo 0 π) (hξ : ξ ∈ Ioo 0 π) (hΔ : β - ξ ∈ Ioo 0 π)
    (hF : F w β ξ = 0)
    (hv : Z w β * (v - 2) = 2 * t w β / w * slideQuadratic w (cot β)) :
    2 < v := by
  rw [← sub_pos, ← mul_pos_iff_of_pos_left (Z_pos_of_F_eq_zero hβ hξ hΔ hF), hv]
  exact mul_pos (div_pos (mul_pos zero_lt_two (t_pos_of_F_eq_zero hΔ hF)) hw.1)
    (slideQuadratic_pos hw _)

end Wedge

namespace DiskChain
open Ladder Side Wedge

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

section Slide

variable (hz : C.rail j.castSucc upper = 0)
include hz

theorem two_lt_deriv_slideF_of_F_eq_zero (hw : C.meanRailAngle j.castSucc ∈ Ioo 0 (π / 2))
    (hF : F (C.meanRailAngle j.castSucc) (C.chordAngle j j.castSucc)
      (C.chordAngle j j.succ) = 0) :
    2 < deriv (C.slideF j) 0 :=
  two_lt_of_stationary_identity hw (C.chordAngle_spec j (Or.inl rfl)).1
    (C.chordAngle_spec j (Or.inr rfl)).1 (C.chordAngle_sub_mem j) hF
    (C.slide_stationary_identity j hz hF)

theorem deriv2_slideThrough_pos_of_stationary (hw : C.meanRailAngle j.castSucc ∈ Ioo 0 (π / 2))
    (hd : deriv (C.slideThrough j) 0 = 0) :
    0 < deriv (deriv (C.slideThrough j)) 0 := by
  have hF := (C.deriv_slideThrough_eq_zero_iff j hz).mp hd
  rw [(C.hasDerivAt_deriv_slideThrough_of_F_eq_zero j hz hF).deriv]
  exact mul_pos (mul_pos (mul_pos zero_lt_two (C.disk j.succ).radius_pos)
    (C.sin_chordAngle_sub_pos j))
    (zero_lt_two.trans (C.two_lt_deriv_slideF_of_F_eq_zero j hz hw hF))

end Slide

end DiskChain
end DelaunayStretch
