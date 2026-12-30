module

public import DelaunayStretch.Criticality.SlideThrough
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set

namespace Wedge

def t (w β : ℝ) : ℝ := w - K w * cot β

def E (w β : ℝ) : ℝ := sin β - t w β * cos β

def D (w β : ℝ) : ℝ := cos β + t w β * sin β

def F (w β ξ : ℝ) : ℝ := t w β - tan ((β - ξ) / 2)

variable {a b w β ξ r : ℝ}

theorem D_eq (hw : w ∈ Ioo 0 π) (hβ : 0 < sin β) :
    D w β = w * cos (β - w) / sin w := by
  have hs := sin_pos_of_mem_Ioo hw
  rw [D, t, K, cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_sub]
  field_simp
  ring

theorem E_mul_sin_add_D_mul_cos (w β ξ : ℝ) :
    E w β * sin ξ + D w β * cos ξ = cos (β - ξ) + t w β * sin (β - ξ) := by
  rw [E, D, cos_sub, sin_sub]
  ring

theorem E_mul_sin_eq (w β : ℝ) : E w β * sin β = 1 - D w β * cos β := by
  apply eq_sub_of_add_eq
  simpa using E_mul_sin_add_D_mul_cos w β β

theorem hasDerivAt_chordSq_exit (a b w : ℝ) :
    HasDerivAt (fun x => chordSq a x w) (2 * (b - a * cos w)) b := by
  have h := hasDerivAt_id' b
  exact (((h.fun_pow 2).const_add (a ^ 2)).fun_sub
    ((h.const_mul (2 * a)).mul_const (cos w))).congr_deriv (by norm_num; ring)

section Chords

variable (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) (hr : 0 < r)
  (hin : a = 2 * r * sin (β - w)) (hout : b = 2 * r * sin β)
include hw hr hin hout

theorem sqrt_chordSq_of_chordAngles : √(chordSq a b w) = 2 * r * sin w := by
  rw [hin, hout, chordSq_of_chordAngles,
    sqrt_sq (mul_pos (mul_pos zero_lt_two hr) (sin_pos_of_mem_Ioo hw)).le]

theorem exit_sub_entrance_mul_cos :
    b - a * cos w = √(chordSq a b w) * cos (β - w) := by
  rw [sqrt_chordSq_of_chordAngles hw hr hin hout, hout, hin,
    show sin β = sin (β - w) * cos w + cos (β - w) * sin w by rw [← sin_add, sub_add_cancel]]
  ring

include ha hb

theorem J_eq_E_mul_sin : J a b w = E w β * sin β := by
  have hβ := (mul_pos_iff_of_pos_left (mul_pos zero_lt_two hr)).mp (hb.trans_eq hout)
  rw [J_eq ha hb hw, k_eq_beta ha hb hw hin hout, E_mul_sin_eq, D_eq hw hβ]
  ring

theorem deriv_f_div_eq_E : deriv (f a b) w / b = E w β := by
  have h := J_eq_E_mul_sin ha hb hw hr hin hout
  have hr' : radius a b w = r := by
    rw [radius, sqrt_chordSq_of_chordAngles hw hr hin hout,
      div_eq_iff (mul_pos zero_lt_two (sin_pos_of_mem_Ioo hw)).ne']
    ring
  rw [J, hr', div_eq_iff (mul_pos zero_lt_two hr).ne'] at h
  rw [div_eq_iff hb.ne', h, hout]
  ring

theorem hasDerivAt_f_opening : HasDerivAt (f a b) (b * E w β) w := by
  refine (hasDerivAt_f ha hb hw).differentiableAt.hasDerivAt.congr_deriv ?_
  rw [mul_comm b]
  exact (div_eq_iff hb.ne').mp (deriv_f_div_eq_E ha hb hw hr hin hout)

theorem hasDerivAt_f_exit : HasDerivAt (fun x => f a x w) (D w β) b := by
  have hβ := (mul_pos_iff_of_pos_left (mul_pos zero_lt_two hr)).mp (hb.trans_eq hout)
  have hq := chordSq_pos ha hb hw
  have hd := (hasDerivAt_chordSq_exit a b w).sqrt hq.ne'
  refine (hd.const_mul (w / sin w)).congr_deriv ?_
  rw [exit_sub_entrance_mul_cos hw hr hin hout, D_eq hw hβ,
    mul_div_mul_left _ _ two_ne_zero, mul_div_cancel_left₀ _ (sqrt_pos.mpr hq).ne']
  ring

theorem hasFDerivAt_f :
    HasFDerivAt (fun p : ℝ × ℝ => f a p.2 p.1)
      ((b * E w β) • ContinuousLinearMap.fst ℝ ℝ ℝ + D w β • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (w, b) := by
  have hc := contDiffAt_f_comp (p := (w, b)) contDiffAt_snd contDiffAt_fst ha hb hw
  have hf := (hc.differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hf.comp_hasDerivAt_of_eq w
    ((hasDerivAt_id' w).prodMk (hasDerivAt_const w b)) rfl).unique
      (hasDerivAt_f_opening ha hb hw hr hin hout)
  have h₂ := (hf.comp_hasDerivAt_of_eq b
    ((hasDerivAt_const b w).prodMk (hasDerivAt_id' b)) rfl).unique
      (hasDerivAt_f_exit ha hb hw hr hin hout)
  refine hf.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => ?_)
  change _ = b * E w β * u + D w β * v
  rw [show (u, v) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, map_smul, h₁, h₂, smul_eq_mul, smul_eq_mul]
  ring

theorem hasDerivAt_f_comp {W B : ℝ → ℝ} {s u v : ℝ}
    (hW : HasDerivAt W u s) (hB : HasDerivAt B v s) (h₁ : W s = w) (h₂ : B s = b) :
    HasDerivAt (fun x => f a (B x) (W x)) (b * E w β * u + D w β * v) s :=
  (hasFDerivAt_f ha hb hw hr hin hout).comp_hasDerivAt_of_eq s (hW.prodMk hB)
    (Prod.ext h₁.symm h₂.symm)

end Chords

theorem sin_mul_tan_half {Δ : ℝ} (hΔ : Δ ∈ Ioo 0 π) :
    sin Δ * tan (Δ / 2) = 1 - cos Δ := by
  have hs : sin Δ = 2 * sin (Δ / 2) * cos (Δ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hc : cos Δ = 1 - 2 * sin (Δ / 2) ^ 2 := by
    rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ _ two_ne_zero]
  rw [hs, hc, mul_assoc, mul_comm (cos _), tan_mul_cos (cos_half_pos hΔ).ne']
  ring

theorem slide_factor (w : ℝ) (hΔ : β - ξ ∈ Ioo 0 π) :
    E w β * sin ξ + D w β * cos ξ - 1 = sin (β - ξ) * F w β ξ := by
  rw [E_mul_sin_add_D_mul_cos, F, mul_sub, sin_mul_tan_half hΔ]
  ring

end Wedge

namespace DiskChain
open Ladder Side Wedge

namespace IsWedge

variable {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)} (h : C.IsWedge i)
include h

theorem partials :
    let a := C.g i.castSucc
    let b := C.g i.succ
    let w := C.meanRailAngle i
    let β := C.thetaOut i
    deriv (f a b) w / b = E w β ∧
    deriv (fun x => f a x w) b = D w β ∧
    D w β = w * cos (β - w) / sin w := by
  obtain ⟨ha, hb⟩ := h.chords_pos
  obtain ⟨hu, huv, hv⟩ := h.chordAngles
  have hr := (C.disk i).radius_pos
  have hin := C.g_entrance_eq_sin_sub i
  have hout := C.g_exit_eq i
  exact ⟨deriv_f_div_eq_E ha hb h.angle_mem hr hin hout,
    (hasDerivAt_f_exit ha hb h.angle_mem hr hin hout).deriv,
    D_eq h.angle_mem (sin_pos_of_pos_of_lt_pi (hu.trans huv) hv)⟩

theorem E_pos : 0 < E (C.meanRailAngle i) (C.thetaOut i) := by
  rw [← h.partials.1]
  exact div_pos (deriv_f_pos h.chords_pos.1 h.chords_pos.2 h.angle_mem) h.chords_pos.2

theorem hasFDerivAt_f :
    let b := C.g i.succ
    let w := C.meanRailAngle i
    let β := C.thetaOut i
    HasFDerivAt (fun p : ℝ × ℝ => f (C.g i.castSucc) p.2 p.1)
      ((b * E w β) • ContinuousLinearMap.fst ℝ ℝ ℝ + D w β • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (w, b) :=
  Wedge.hasFDerivAt_f h.chords_pos.1 h.chords_pos.2 h.angle_mem (C.disk i).radius_pos
    (C.g_entrance_eq_sin_sub i) (C.g_exit_eq i)

end IsWedge

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (hz : C.rail j.castSucc upper = 0)
include hz

theorem hasDerivAt_slideThrough_of_chords {s r β : ℝ} (hs : s ∈ C.slideDomain j)
    (hr : 0 < r)
    (hin : C.g j.castSucc.castSucc = 2 * r * sin (β - (C.meanRailAngle j.castSucc + s)))
    (hout : C.slideLength j s = 2 * r * sin β) :
    let w := C.meanRailAngle j.castSucc + s
    let ξ := C.chordAngle j j.succ + s
    HasDerivAt (C.slideThrough j)
      (2 * (C.disk j.succ).radius * (E w β * sin ξ + D w β * cos ξ - 1)) s := by
  have h : C.IsWedge j.castSucc := ⟨upper, hz⟩
  have hw := (hasDerivAt_id' s).const_add (C.meanRailAngle j.castSucc)
  have hb := C.hasDerivAt_slideLength j hs.1
  have hf := hasDerivAt_f_comp h.chords_pos.1 (C.slideLength_pos j hs.1) hs.2 hr hin hout
    hw hb rfl rfl
  have hd := (hasDerivAt_id' s).const_mul (2 * (C.disk j.succ).radius)
  refine ((hf.add_const (C.rail j.succ lower)).fun_sub hd).congr_deriv ?_
  dsimp only
  rw [C.slideLength_eq j hs.1]
  ring

theorem hasDerivAt_slideThrough :
    let w := C.meanRailAngle j.castSucc
    let β := C.chordAngle j j.castSucc
    let ξ := C.chordAngle j j.succ
    HasDerivAt (C.slideThrough j)
      (2 * (C.disk j.succ).radius * sin (β - ξ) * F w β ξ) 0 := by
  have hd := C.hasDerivAt_slideThrough_of_chords j hz (C.zero_mem_slideDomain j hz)
    (C.disk j.castSucc).radius_pos (β := C.thetaOut j.castSucc)
    (by rw [add_zero, ← C.g_entrance_eq_sin_sub]) (by rw [slideLength_zero, C.g_exit_eq])
  simpa only [add_zero, thetaOut_castSucc, slide_factor _ (C.chordAngle_sub_mem j),
    ← mul_assoc] using hd

theorem deriv_slideThrough_eq_zero_iff :
    deriv (C.slideThrough j) 0 = 0 ↔
      F (C.meanRailAngle j.castSucc) (C.chordAngle j j.castSucc) (C.chordAngle j j.succ) = 0 := by
  rw [(C.hasDerivAt_slideThrough j hz).deriv, mul_eq_zero_iff_left
    (mul_pos (mul_pos zero_lt_two (C.disk j.succ).radius_pos) (C.sin_chordAngle_sub_pos j)).ne']

end DiskChain
end DelaunayStretch
