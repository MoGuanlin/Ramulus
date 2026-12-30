module

public import DelaunayStretch.Criticality.WedgeDerivatives
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Wedge
open Filter Real Set
open scoped Topology

def K (w : ℝ) : ℝ := 1 - w * cot w

def k (a b w : ℝ) : ℝ := deriv (radius a b) w / radius a b w

def J (a b w : ℝ) : ℝ := deriv (f a b) w / (2 * radius a b w)

def κ (a b w : ℝ) : ℝ := deriv (deriv (f a b)) w / deriv (f a b) w

variable {a b w : ℝ}

theorem K_pos (hw : w ∈ Ioo 0 π) : 0 < K w := by
  rw [K, cot_eq_cos_div_sin, ← mul_div_assoc]
  exact sub_pos.mpr ((div_lt_one (sin_pos_of_mem_Ioo hw)).mpr (mul_cos_lt_sin hw))

theorem hasDerivAt_chordSq (a b w : ℝ) :
    HasDerivAt (chordSq a b) (2 * a * b * sin w) w := by
  have hd := ((hasDerivAt_cos w).const_mul (2 * a * b)).const_sub (a ^ 2 + b ^ 2)
  exact hd.congr_deriv (by ring)

theorem hasDerivAt_radius (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (radius a b) (radius a b w * k a b w) w := by
  have hn := (hasDerivAt_chordSq a b w).sqrt (chordSq_pos ha hb hw).ne'
  have hd := hn.fun_div ((hasDerivAt_sin w).const_mul 2)
    (mul_pos zero_lt_two (sin_pos_of_mem_Ioo hw)).ne'
  rw [k, mul_div_cancel₀ _ (radius_pos ha hb hw).ne']
  exact hd.differentiableAt.hasDerivAt

theorem k_eq (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    k a b w = a * b * sin w / chordSq a b w - cot w := by
  have hq := chordSq_pos ha hb hw
  have hn := (hasDerivAt_chordSq a b w).sqrt hq.ne'
  change logDeriv (fun t => √(chordSq a b t) / (2 * sin t)) w = _
  rw [logDeriv_fun_div w (sqrt_pos.mpr hq).ne' (mul_pos zero_lt_two (sin_pos_of_mem_Ioo hw)).ne'
    hn.differentiableAt ((hasDerivAt_sin w).const_mul 2).differentiableAt,
    logDeriv_const_mul w 2 two_ne_zero, logDeriv_sin, logDeriv_apply, hn.deriv,
    div_div, mul_assoc 2 (√(chordSq a b w)), ← sq, sq_sqrt hq.le]
  ring

theorem k_add_cot_eq (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    k a b w + cot w = a * b * sin w / chordSq a b w := by
  rw [k_eq ha hb hw, sub_add_cancel]

theorem neg_cot_lt_k (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    -cot w < k a b w := by
  rw [neg_lt_iff_pos_add, k_add_cot_eq ha hb hw]
  exact div_pos (mul_pos (mul_pos ha hb) (sin_pos_of_mem_Ioo hw)) (chordSq_pos ha hb hw)

theorem chordSq_of_chordAngles (r β w : ℝ) :
    chordSq (2 * r * sin (β - w)) (2 * r * sin β) w = (2 * r * sin w) ^ 2 := by
  rw [chordSq, sin_sub]
  simp only [mul_pow, sub_sq, cos_sq' β, sin_sq w]
  ring

theorem k_eq_beta (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) {r β : ℝ}
    (hin : a = 2 * r * sin (β - w)) (hout : b = 2 * r * sin β) :
    k a b w = -(cos (β - w) * cos β) / sin w := by
  have hs := (sin_pos_of_mem_Ioo hw).ne'
  have hq := (chordSq_pos ha hb hw).ne'
  have hc : cos w = cos β * cos (β - w) + sin β * sin (β - w) := by
    rw [← cos_sub, sub_sub_cancel]
  rw [k_eq ha hb hw, cot_eq_cos_div_sin]
  field_simp
  rw [hin, hout, chordSq_of_chordAngles, hc]
  ring

theorem hasDerivAt_cot (hw : w ∈ Ioo 0 π) : HasDerivAt cot (-(1 + cot w ^ 2)) w := by
  have hs := (sin_pos_of_mem_Ioo hw).ne'
  have hd := (hasDerivAt_cos w).fun_div (hasDerivAt_sin w) hs
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall cot_eq_cos_div_sin)).congr_deriv ?_
  rw [cot_eq_cos_div_sin]
  field_simp
  ring

theorem hasDerivAt_k_add_cot (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (fun t => k a b t + cot t)
      ((k a b w + cot w) * cot w - 2 * (k a b w + cot w) ^ 2) w := by
  have hs := (sin_pos_of_mem_Ioo hw).ne'
  have hq := (chordSq_pos ha hb hw).ne'
  have hd := ((hasDerivAt_sin w).const_mul (a * b)).fun_div (hasDerivAt_chordSq a b w) hq
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht using k_add_cot_eq ha hb ht
  · rw [k_add_cot_eq ha hb hw, cot_eq_cos_div_sin]
    field_simp

theorem hasDerivAt_k (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (k a b) (1 - 3 * k a b w * cot w - 2 * k a b w ^ 2) w := by
  have hd := (hasDerivAt_k_add_cot ha hb hw).fun_sub (hasDerivAt_cot hw)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  exact Eventually.of_forall fun _ => (add_sub_cancel_right _ _).symm

theorem hasDerivAt_deriv_radius (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (deriv (radius a b))
      (radius a b w * (1 - 3 * k a b w * cot w - k a b w ^ 2)) w := by
  have hd := (hasDerivAt_radius ha hb hw).fun_mul (hasDerivAt_k ha hb hw)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht using (hasDerivAt_radius ha hb ht).deriv

theorem deriv2_radius_div_radius (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    deriv (deriv (radius a b)) w / radius a b w =
      1 - 3 * k a b w * cot w - k a b w ^ 2 := by
  rw [(hasDerivAt_deriv_radius ha hb hw).deriv, mul_div_cancel_left₀ _ (radius_pos ha hb hw).ne']

theorem deriv_f_eq (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    deriv (f a b) w = 2 * deriv (radius a b) w * w + 2 * radius a b w := by
  have hr := (hasDerivAt_radius ha hb hw).differentiableAt.hasDerivAt
  have hf : f a b = fun t => 2 * radius a b t * t := funext (f_eq_two_mul_radius a b)
  rw [hf, ((hr.const_mul 2).fun_mul (hasDerivAt_id' w)).deriv, mul_one]

theorem J_eq (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    J a b w = 1 + w * k a b w := by
  rw [J, deriv_f_eq ha hb hw, (hasDerivAt_radius ha hb hw).deriv,
    div_eq_iff (mul_pos zero_lt_two (radius_pos ha hb hw)).ne']
  ring

theorem K_lt_J (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    K w < J a b w := by
  rw [K, J_eq ha hb hw, sub_eq_add_neg, ← mul_neg]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (neg_cot_lt_k ha hb hw) hw.1) _

theorem J_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) : 0 < J a b w :=
  (K_pos hw).trans (K_lt_J ha hb hw)

theorem one_add_mul_k_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    0 < 1 + w * k a b w :=
  (J_pos ha hb hw).trans_eq (J_eq ha hb hw)

theorem κ_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) : 0 < κ a b w :=
  div_pos (deriv2_f_pos ha hb hw) (deriv_f_pos ha hb hw)

theorem deriv2_f_div_diameter (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    deriv (deriv (f a b)) w / (2 * radius a b w) = J a b w * κ a b w := by
  rw [J, κ, div_mul_eq_mul_div, mul_div_cancel₀ _ (deriv_f_pos ha hb hw).ne']

theorem J_mul_κ (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    J a b w * κ a b w =
      2 * k a b w + w * (1 - 3 * k a b w * cot w - k a b w ^ 2) := by
  have hr := hasDerivAt_radius ha hb hw
  have hr' := hasDerivAt_deriv_radius ha hb hw
  have hd := ((hr'.const_mul 2).fun_mul (hasDerivAt_id' w)).fun_add (hr.const_mul 2)
  have he : deriv (f a b) =ᶠ[𝓝 w] fun t => 2 * deriv (radius a b) t * t + 2 * radius a b t := by
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht using deriv_f_eq ha hb ht
  rw [← deriv2_f_div_diameter ha hb hw, (hd.congr_of_eventuallyEq he).deriv, hr.deriv,
    div_eq_iff (mul_pos zero_lt_two (radius_pos ha hb hw)).ne']
  ring

theorem κ_add_k_eq (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    κ a b w + k a b w = (w + 3 * K w * k a b w) / (1 + w * k a b w) := by
  rw [← J_eq ha hb hw, eq_div_iff (J_pos ha hb hw).ne', mul_comm, mul_add,
    J_mul_κ ha hb hw, J_eq ha hb hw, K]
  ring

end DelaunayStretch.Wedge

namespace DelaunayStretch.DiskChain.IsWedge
open Real Wedge

variable {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)}

theorem k_eq (hw : C.IsWedge i) :
    k (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) =
      -(cos (C.thetaIn i) * cos (C.thetaOut i)) / sin (C.meanRailAngle i) := by
  rw [k_eq_beta hw.chords_pos.1 hw.chords_pos.2 hw.angle_mem
    (C.g_entrance_eq_sin_sub i) (C.g_exit_eq i), meanRailAngle, sub_sub_cancel]

theorem normalized_derivatives (hw : C.IsWedge i) :
    let a := C.g i.castSucc
    let b := C.g i.succ
    let w := C.meanRailAngle i
    let r := (C.disk i).radius
    deriv (deriv (radius a b)) w / r = 1 - 3 * k a b w * cot w - k a b w ^ 2 ∧
    deriv (f a b) w / (2 * r) = 1 + w * k a b w ∧
    deriv (deriv (f a b)) w / (2 * r) = J a b w * κ a b w := by
  obtain ⟨ha, hb⟩ := hw.chords_pos
  dsimp only
  rw [← hw.radius_eq]
  exact ⟨deriv2_radius_div_radius ha hb hw.angle_mem, J_eq ha hb hw.angle_mem,
    deriv2_f_div_diameter ha hb hw.angle_mem⟩

end DelaunayStretch.DiskChain.IsWedge
