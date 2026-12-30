module

public import DelaunayStretch.Criticality.SlideDerivatives
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Real Set
open scoped ContDiff Topology

namespace Wedge

def exitAngle (a b w : ℝ) : ℝ := π / 2 - arctan ((cos w - a / b) / sin w)

variable {a b w β ξ r : ℝ}

theorem exitAngle_mem (a b w : ℝ) : exitAngle a b w ∈ Ioo 0 π := by
  obtain ⟨hl, hu⟩ := arctan_mem_Ioo ((cos w - a / b) / sin w)
  rw [exitAngle]
  exact ⟨sub_pos.mpr hu, by linarith⟩

theorem cot_exitAngle (a b w : ℝ) : cot (exitAngle a b w) = (cos w - a / b) / sin w := by
  rw [exitAngle, cot_eq_cos_div_sin, cos_pi_div_two_sub, sin_pi_div_two_sub,
    ← tan_eq_sin_div_cos, tan_arctan]

theorem exitAngle_ratio (a b : ℝ) (hw : w ∈ Ioo 0 π) :
    a / b = cos w - cot (exitAngle a b w) * sin w := by
  rw [cot_exitAngle, div_mul_cancel₀ _ (sin_pos_of_mem_Ioo hw).ne', sub_sub_cancel]

theorem exitAngle_of_chords (hw : w ∈ Ioo 0 π) (hβ : β ∈ Ioo 0 π) (hr : 0 < r)
    (hin : a = 2 * r * sin (β - w)) (hout : b = 2 * r * sin β) :
    exitAngle a b w = β := by
  have he : (cos w - a / b) / sin w = tan (π / 2 - β) := by
    rw [hin, hout, mul_div_mul_left _ _ (mul_pos zero_lt_two hr).ne', sin_sub,
      tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
    have hs := sin_pos_of_mem_Ioo hw
    have hb := sin_pos_of_mem_Ioo hβ
    field_simp
    ring
  rw [exitAngle, he, arctan_tan (by linarith [hβ.2]) (by linarith [hβ.1]), sub_sub_cancel]

theorem exitAngle_chords (a : ℝ) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    let β := exitAngle a b w
    a = 2 * radius a b w * sin (β - w) ∧ b = 2 * radius a b w * sin β := by
  intro β
  have hs : 0 < sin β := sin_pos_of_mem_Ioo (exitAngle_mem a b w)
  let r := b / (2 * sin β)
  have hr : 0 < r := div_pos hb (mul_pos zero_lt_two hs)
  have hout : b = 2 * r * sin β := by unfold r; field_simp
  have hin : a = 2 * r * sin (β - w) := by
    have he : a / b = cos w - cot β * sin w := exitAngle_ratio a b hw
    rw [div_eq_iff hb.ne', cot_eq_cos_div_sin] at he
    rw [he, sin_sub]
    unfold r
    field_simp
  have he : radius a b w = r := by
    rw [radius, sqrt_chordSq_of_chordAngles hw hr hin hout,
      div_eq_iff (mul_pos zero_lt_two (sin_pos_of_mem_Ioo hw)).ne']
    ring
  rw [he]
  exact ⟨hin, hout⟩

theorem hasDerivAt_exitAngle (a : ℝ) {B : ℝ → ℝ} (hw : w ∈ Ioo 0 π) (hb : 0 < B 0)
    (hd : HasDerivAt B (cot ξ * B 0) 0) :
    let c := cot (exitAngle a (B 0) w)
    HasDerivAt (fun s => exitAngle a (B s) (w + s))
      (1 + (cot w - c) * (c - cot ξ) / (1 + c ^ 2)) 0 := by
  have hW := (hasDerivAt_id' (0 : ℝ)).const_add w
  have hR : HasDerivAt (fun s => a / B s) (-(a / B 0) * cot ξ) 0 := by
    refine ((hasDerivAt_const 0 a).fun_div hd hb.ne').congr_deriv ?_
    field_simp
    ring
  have hs := sin_pos_of_mem_Ioo hw
  have hc := (hW.cos.fun_sub hR).fun_div hW.sin (by simpa using hs.ne')
  refine (hc.arctan.const_sub (π / 2)).congr_deriv ?_
  rw [add_zero, ← cot_exitAngle, exitAngle_ratio a (B 0) hw, cot_eq_cos_div_sin w]
  field_simp
  ring

def Z (w β : ℝ) : ℝ := 1 - t w β ^ 2 - 2 * t w β * cot β

theorem t_pos_of_F_eq_zero (hΔ : β - ξ ∈ Ioo 0 π) (hF : F w β ξ = 0) : 0 < t w β := by
  rw [show t w β = tan ((β - ξ) / 2) from sub_eq_zero.mp hF]
  exact tan_pos_of_pos_of_lt_pi_div_two (half_pos hΔ.1) (by linarith [hΔ.2])

theorem Z_eq_of_F_eq_zero (hβ : β ∈ Ioo 0 π) (hΔ : β - ξ ∈ Ioo 0 π)
    (hF : F w β ξ = 0) :
    Z w β = (1 + t w β ^ 2) * sin ξ / sin β := by
  have hc : cos (β - ξ) ≠ -1 := by
    rw [← cos_pi]
    exact (cos_lt_cos_of_nonneg_of_le_pi hΔ.1.le le_rfl hΔ.2).ne'
  have hs : sin ξ = sin β * cos (β - ξ) - cos β * sin (β - ξ) := by
    rw [← sin_sub, sub_sub_cancel]
  have ht : t w β = tan ((β - ξ) / 2) := sub_eq_zero.mp hF
  have hb := sin_pos_of_mem_Ioo hβ
  rw [Z, hs, cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq _ hc,
    sin_eq_two_mul_tan_half_div_one_add_tan_half_sq (β - ξ), ← ht, cot_eq_cos_div_sin]
  field_simp

theorem Z_pos_of_F_eq_zero (hβ : β ∈ Ioo 0 π) (hξ : ξ ∈ Ioo 0 π)
    (hΔ : β - ξ ∈ Ioo 0 π) (hF : F w β ξ = 0) : 0 < Z w β := by
  rw [Z_eq_of_F_eq_zero hβ hΔ hF]
  exact div_pos (mul_pos (by positivity) (sin_pos_of_mem_Ioo hξ)) (sin_pos_of_mem_Ioo hβ)

theorem cot_sub_of_F_eq_zero (hβ : β ∈ Ioo 0 π) (hξ : ξ ∈ Ioo 0 π)
    (hΔ : β - ξ ∈ Ioo 0 π) (hF : F w β ξ = 0) :
    (cot β - cot ξ) / (1 + cot β ^ 2) = -2 * t w β / Z w β := by
  have hb := sin_pos_of_mem_Ioo hβ
  have hx := sin_pos_of_mem_Ioo hξ
  have ht : t w β = tan ((β - ξ) / 2) := sub_eq_zero.mp hF
  have hs : 2 * t w β = sin (β - ξ) * (1 + t w β ^ 2) := by
    rw [ht]
    exact ((eq_div_iff (by positivity)).mp
      (sin_eq_two_mul_tan_half_div_one_add_tan_half_sq (β - ξ))).symm
  have hc : 1 + cot β ^ 2 = 1 / sin β ^ 2 := by
    rw [cot_eq_cos_div_sin, div_pow, cos_sq']
    field_simp
    ring
  rw [Z_eq_of_F_eq_zero hβ hΔ hF, neg_mul, hs, hc, cot_eq_cos_div_sin,
    cot_eq_cos_div_sin, sin_sub]
  field_simp
  ring

theorem hasDerivAt_K (hw : w ∈ Ioo 0 π) :
    HasDerivAt K (w + (K w ^ 2 - K w) / w) w := by
  refine (((hasDerivAt_id' w).fun_mul (hasDerivAt_cot hw)).const_sub 1).congr_deriv ?_
  rw [K]
  have hw' := hw.1
  field_simp
  ring

theorem hasDerivAt_F_comp {B : ℝ → ℝ} {u : ℝ} (hw : w ∈ Ioo 0 π)
    (hβ : β ∈ Ioo 0 π) (hΔ : β - ξ ∈ Ioo 0 π) (hB : HasDerivAt B u 0)
    (h₀ : B 0 = β) :
    HasDerivAt (fun s => F (w + s) (B s) (ξ + s))
      (1 - deriv K w * cot β + K w * (1 + cot β ^ 2) * u -
        (1 + tan ((β - ξ) / 2) ^ 2) / 2 * (u - 1)) 0 := by
  have hW := (hasDerivAt_id' (0 : ℝ)).const_add w
  have hK := (hasDerivAt_K hw).differentiableAt.hasDerivAt.comp_of_eq 0 hW (add_zero w).symm
  have hc := (hasDerivAt_cot hβ).comp_of_eq 0 hB h₀.symm
  have hd := (hB.fun_sub ((hasDerivAt_id' (0 : ℝ)).const_add ξ)).div_const 2
  have hn := (cos_half_pos hΔ).ne'
  have ht := (hasDerivAt_tan hn).comp_of_eq 0 hd (by rw [h₀, add_zero])
  refine ((hW.fun_sub (hK.fun_mul hc)).fun_sub ht).congr_deriv ?_
  simp only [Function.comp_apply, h₀, add_zero, one_div, ← inv_one_add_tan_sq hn, inv_inv]
  ring

def A₀ (w : ℝ) : ℝ := w ^ 2 - K w * (K w - 1) * (K w - 2)

def B₀ (w : ℝ) : ℝ := K w * w * (K w - 1)

def C₀ (w : ℝ) : ℝ := (1 - K w) * (w ^ 2 - K w)

def slideQuadratic (w c : ℝ) : ℝ := A₀ w * c ^ 2 + 2 * B₀ w * c + C₀ w

theorem stationary_quadratic {u v : ℝ} (hw : w ∈ Ioo 0 π) (hZ : 0 < Z w β)
    (hu : u - 1 = -2 * t w β * (cot w - cot β) / Z w β)
    (hv : v = 1 - deriv K w * cot β + K w * (1 + cot β ^ 2) * u -
      (1 + t w β ^ 2) / 2 * (u - 1)) :
    Z w β * (v - 2) = 2 * t w β / w * slideQuadratic w (cot β) := by
  have hw' := hw.1
  have hc : cot w = (1 - K w) / w := by
    rw [K, sub_sub_cancel, mul_div_cancel_left₀ _ hw'.ne']
  rw [hv, (hasDerivAt_K hw).deriv, sub_eq_iff_eq_add.mp hu, hc]
  field_simp
  rw [Z, t, slideQuadratic, A₀, B₀, C₀]
  ring

end Wedge

namespace DiskChain
open Side Wedge

variable {n : ℕ}

theorem IsWedge.exitAngle_eq {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i) :
    exitAngle (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) = C.thetaOut i := by
  obtain ⟨hu, huv, hv⟩ := hw.chordAngles
  exact exitAngle_of_chords hw.angle_mem ⟨hu.trans huv, hv⟩ (C.disk i).radius_pos
    (C.g_entrance_eq_sin_sub i) (C.g_exit_eq i)

variable (C : DiskChain n) (j : Fin n)

def slideBeta (s : ℝ) : ℝ :=
  exitAngle (C.g j.castSucc.castSucc) (C.slideLength j s) (C.meanRailAngle j.castSucc + s)

def slideF (s : ℝ) : ℝ :=
  F (C.meanRailAngle j.castSucc + s) (C.slideBeta j s) (C.chordAngle j j.succ + s)

theorem contDiffAt_slideBeta {s : ℝ} (hs : s ∈ C.slideDomain j) :
    ContDiffAt ℝ ∞ (C.slideBeta j) s := by
  have hw : ContDiffAt ℝ ∞ (fun x => C.meanRailAngle j.castSucc + x) s :=
    contDiffAt_const.add contDiffAt_id
  have hr : ContDiffAt ℝ ∞ (fun x => C.g j.castSucc.castSucc / C.slideLength j x) s :=
    contDiffAt_const.div (C.contDiffAt_slideLength j hs.1) (C.slideLength_pos j hs.1).ne'
  exact contDiffAt_const.sub
    (((hw.cos.sub hr).div hw.sin (sin_pos_of_mem_Ioo hs.2).ne').arctan)

variable (hz : C.rail j.castSucc upper = 0)
include hz

theorem slideBeta_zero : C.slideBeta j 0 = C.chordAngle j j.castSucc := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  rw [slideBeta, slideLength_zero, add_zero, hw.exitAngle_eq, thetaOut_castSucc]

theorem slideF_zero :
    C.slideF j 0 = F (C.meanRailAngle j.castSucc) (C.chordAngle j j.castSucc)
      (C.chordAngle j j.succ) := by
  rw [slideF, C.slideBeta_zero j hz, add_zero, add_zero]

theorem slideBeta_chords {s : ℝ} (hs : s ∈ C.slideDomain j) :
    let r := (C.slideDisk j hz s).radius
    let β := C.slideBeta j s
    C.g j.castSucc.castSucc = 2 * r * sin (β - (C.meanRailAngle j.castSucc + s)) ∧
    C.slideLength j s = 2 * r * sin β := by
  rw [C.slideDisk_radius j hz hs]
  exact exitAngle_chords _ (C.slideLength_pos j hs.1) hs.2

theorem eventually_slideBeta_sub_mem :
    ∀ᶠ s in 𝓝 0, C.slideBeta j s - (C.chordAngle j j.succ + s) ∈ Ioo 0 π := by
  have hc := (C.contDiffAt_slideBeta j (C.zero_mem_slideDomain j hz)).continuousAt
  apply (hc.sub (continuousAt_const.add continuousAt_id)).eventually_mem
  apply isOpen_Ioo.mem_nhds
  change C.slideBeta j 0 - (C.chordAngle j j.succ + 0) ∈ Ioo 0 π
  rw [C.slideBeta_zero j hz, add_zero]
  exact C.chordAngle_sub_mem j

theorem eventuallyEq_deriv_slideThrough :
    deriv (C.slideThrough j) =ᶠ[𝓝 0] fun s =>
      2 * (C.disk j.succ).radius * sin (C.slideBeta j s - (C.chordAngle j j.succ + s)) *
        C.slideF j s := by
  filter_upwards [C.eventually_slideDomain j hz, C.eventually_slideBeta_sub_mem j hz] with s hs hΔ
  obtain ⟨hin, hout⟩ := C.slideBeta_chords j hz hs
  rw [(C.hasDerivAt_slideThrough_of_chords j hz hs (C.slideDisk j hz s).radius_pos hin hout).deriv,
    slide_factor _ hΔ, ← mul_assoc, slideF]

theorem hasDerivAt_slideBeta :
    let w := C.meanRailAngle j.castSucc
    let c := cot (C.chordAngle j j.castSucc)
    let ξ := C.chordAngle j j.succ
    HasDerivAt (C.slideBeta j) (1 + (cot w - c) * (c - cot ξ) / (1 + c ^ 2)) 0 := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  have hs := (C.zero_mem_slideDomain j hz).1
  have hb := C.slideLength_pos j hs
  have hd := (C.hasDerivAt_slideLength j hs).differentiableAt.hasDerivAt
  have h := hasDerivAt_exitAngle (C.g j.castSucc.castSucc) hw.angle_mem hb
    (hd.congr_deriv ((div_eq_iff hb.ne').mp (C.deriv_slideLength_div j hs)))
  dsimp only at h
  rw [add_zero, slideLength_zero, hw.exitAngle_eq, thetaOut_castSucc] at h
  exact h

theorem hasDerivAt_slideF :
    let w := C.meanRailAngle j.castSucc
    let β := C.chordAngle j j.castSucc
    let ξ := C.chordAngle j j.succ
    let u := deriv (C.slideBeta j) 0
    HasDerivAt (C.slideF j)
      (1 - deriv K w * cot β + K w * (1 + cot β ^ 2) * u -
        (1 + tan ((β - ξ) / 2) ^ 2) / 2 * (u - 1)) 0 := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  exact hasDerivAt_F_comp hw.angle_mem (C.chordAngle_spec j (Or.inl rfl)).1
    (C.chordAngle_sub_mem j) (C.hasDerivAt_slideBeta j hz).differentiableAt.hasDerivAt
    (C.slideBeta_zero j hz)

variable (hF : F (C.meanRailAngle j.castSucc) (C.chordAngle j j.castSucc)
  (C.chordAngle j j.succ) = 0)
include hF

theorem deriv_slideBeta_sub_one_of_F_eq_zero :
    let w := C.meanRailAngle j.castSucc
    let β := C.chordAngle j j.castSucc
    deriv (C.slideBeta j) 0 - 1 = -2 * t w β * (cot w - cot β) / Z w β := by
  have hc := cot_sub_of_F_eq_zero (C.chordAngle_spec j (Or.inl rfl)).1
    (C.chordAngle_spec j (Or.inr rfl)).1 (C.chordAngle_sub_mem j) hF
  dsimp only
  rw [(C.hasDerivAt_slideBeta j hz).deriv, add_sub_cancel_left, mul_div_assoc, hc]
  ring

theorem slide_stationary_identity :
    let w := C.meanRailAngle j.castSucc
    let β := C.chordAngle j j.castSucc
    Z w β * (deriv (C.slideF j) 0 - 2) = 2 * t w β / w * slideQuadratic w (cot β) := by
  have hw : C.IsWedge j.castSucc := ⟨upper, hz⟩
  have hZ := Z_pos_of_F_eq_zero (C.chordAngle_spec j (Or.inl rfl)).1
    (C.chordAngle_spec j (Or.inr rfl)).1 (C.chordAngle_sub_mem j) hF
  refine stationary_quadratic hw.angle_mem hZ (C.deriv_slideBeta_sub_one_of_F_eq_zero j hz hF) ?_
  rw [(C.hasDerivAt_slideF j hz).deriv, show t _ _ = _ from sub_eq_zero.mp hF]

theorem hasDerivAt_deriv_slideThrough_of_F_eq_zero :
    HasDerivAt (deriv (C.slideThrough j))
      (2 * (C.disk j.succ).radius * sin (C.chordAngle j j.castSucc - C.chordAngle j j.succ) *
        deriv (C.slideF j) 0) 0 := by
  have hd := (C.hasDerivAt_slideBeta j hz).fun_sub
    ((hasDerivAt_id' (0 : ℝ)).const_add (C.chordAngle j j.succ))
  have hp := (hd.sin.const_mul (2 * (C.disk j.succ).radius)).fun_mul
    (C.hasDerivAt_slideF j hz).differentiableAt.hasDerivAt
  refine (hp.congr_of_eventuallyEq (C.eventuallyEq_deriv_slideThrough j hz)).congr_deriv ?_
  rw [C.slideF_zero j hz, hF, mul_zero, zero_add, C.slideBeta_zero j hz, add_zero]

end DiskChain
end DelaunayStretch
