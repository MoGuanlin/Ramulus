module

public import DelaunayStretch.Criticality.WedgeIdentities
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Wedge
open Real Set

variable {a b w z : ℝ}

theorem K_mul_sin (hw : w ∈ Ioo 0 π) :
    K w * sin w = sin w - w * cos w := by
  rw [K, sub_mul, one_mul, mul_assoc, cot_eq_cos_div_sin,
    div_mul_cancel₀ _ (sin_pos_of_mem_Ioo hw).ne']

theorem sq_lt_three_mul_K (hw : w ∈ Ioo 0 π) : w ^ 2 < 3 * K w := by
  let g (t : ℝ) := sin t - t * cos t - t ^ 2 / 3 * sin t
  have hm : StrictMonoOn g (Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold g; fun_prop) ?_
    rw [interior_Icc]
    intro t ht
    have h := hasDerivAt_id' t
    have hd := ((hasDerivAt_sin t).fun_sub (h.fun_mul (hasDerivAt_cos t))).fun_sub
      (((h.fun_pow 2).div_const 3).fun_mul (hasDerivAt_sin t))
    have hg : HasDerivAt g (t * (sin t - t * cos t) / 3) t := hd.congr_deriv (by ring)
    rw [hg.deriv]
    exact div_pos (mul_pos ht.1 (sub_pos.mpr (mul_cos_lt_sin ht))) (by norm_num)
  have h := hm (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hw) hw.1
  simp only [g, sin_zero, zero_mul, mul_zero, sub_zero] at h
  rw [← mul_lt_mul_iff_left₀ (sin_pos_of_mem_Ioo hw), mul_assoc, K_mul_sin hw]
  linarith only [h]

def curvatureQuotient (w z : ℝ) : ℝ := (w + 3 * K w * z) / (1 + w * z)

theorem curvatureQuotient_k (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    curvatureQuotient w (k a b w) = κ a b w + k a b w :=
  (κ_add_k_eq ha hb hw).symm

theorem K_le_one_add_mul (hw : w ∈ Ioo 0 π) (hz : -cot w ≤ z) :
    K w ≤ 1 + w * z := by
  rw [K, sub_eq_add_neg, ← mul_neg]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hz hw.1.le) _

theorem strictMonoOn_curvatureQuotient_of_pos (hw : w ∈ Ioo 0 π) :
    StrictMonoOn (curvatureQuotient w) {z | 0 < 1 + w * z} := by
  intro x hx y hy hxy
  rw [curvatureQuotient, curvatureQuotient, div_lt_div_iff₀ hx hy]
  linarith only [mul_pos (sub_pos.mpr (sq_lt_three_mul_K hw)) (sub_pos.mpr hxy)]

theorem strictMonoOn_curvatureQuotient (hw : w ∈ Ioo 0 π) :
    StrictMonoOn (curvatureQuotient w) (Ici (-cot w)) :=
  (strictMonoOn_curvatureQuotient_of_pos hw).mono fun _ hz =>
    (K_pos hw).trans_le (K_le_one_add_mul hw hz)

@[simp] theorem curvatureQuotient_zero (w : ℝ) : curvatureQuotient w 0 = w := by
  simp [curvatureQuotient]

theorem curvatureQuotient_neg_cot (hw : w ∈ Ioo 0 π) :
    curvatureQuotient w (-cot w) = w / K w - 3 * cot w := by
  rw [curvatureQuotient, mul_neg w, ← sub_eq_add_neg, ← K, mul_neg, ← sub_eq_add_neg,
    sub_div, mul_right_comm 3, mul_div_cancel_right₀ _ (K_pos hw).ne']

def curvatureNumerator (w : ℝ) : ℝ :=
  w * (1 + 14 * cos w ^ 2) + (4 * w ^ 2 - 15) * sin w * cos w

@[simp] theorem curvatureNumerator_zero : curvatureNumerator 0 = 0 := by
  simp [curvatureNumerator]

theorem hasDerivAt_curvatureNumerator (hw : w ∈ Ioo 0 π) :
    HasDerivAt curvatureNumerator (4 * sin w ^ 2 * (3 * K w + K w ^ 2 - w ^ 2)) w := by
  have h := hasDerivAt_id' w
  have hc := hasDerivAt_cos w
  have h₁ := h.fun_mul (((hc.fun_pow 2).const_mul 14).const_add 1)
  have h₂ := ((((h.fun_pow 2).const_mul 4).sub_const 15).fun_mul (hasDerivAt_sin w)).fun_mul hc
  refine (h₁.fun_add h₂).congr_deriv ?_
  have he : sin w ^ 2 * (3 * K w + K w ^ 2 - w ^ 2) =
      3 * sin w * (K w * sin w) + (K w * sin w) ^ 2 - (w * sin w) ^ 2 := by ring
  rw [mul_assoc 4 (sin w ^ 2), he, K_mul_sin hw]
  norm_num
  linarith only [sin_sq_add_cos_sq w]

theorem strictMonoOn_curvatureNumerator : StrictMonoOn curvatureNumerator (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold curvatureNumerator; fun_prop) ?_
  rw [interior_Icc]
  intro t ht
  rw [(hasDerivAt_curvatureNumerator ht).deriv]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sin_pos_of_mem_Ioo ht)))
    (sub_pos.mpr ((sq_lt_three_mul_K ht).trans_le (le_add_of_nonneg_right (sq_nonneg _))))

theorem curvatureNumerator_pos (hw : w ∈ Ioo 0 π) : 0 < curvatureNumerator w := by
  simpa only [curvatureNumerator_zero] using
    strictMonoOn_curvatureNumerator (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hw) hw.1

theorem curvatureNumerator_eq (hw : w ∈ Ioo 0 π) :
    curvatureNumerator w =
      5 * K w * sin w ^ 2 * (curvatureQuotient w (-cot w) - 4 / 5 * w) := by
  have hk := (K_pos hw).ne'
  have hs := (sin_pos_of_mem_Ioo hw).ne'
  rw [curvatureNumerator, curvatureQuotient_neg_cot hw]
  field_simp
  rw [K, cot_eq_cos_div_sin]
  field_simp
  linear_combination -w * sin_sq_add_cos_sq w

theorem lt_curvatureQuotient_neg_cot (hw : w ∈ Ioo 0 π) :
    4 / 5 * w < curvatureQuotient w (-cot w) := by
  have h := curvatureNumerator_pos hw
  rw [curvatureNumerator_eq hw] at h
  exact sub_pos.mp (pos_of_mul_pos_right h
    (mul_nonneg (mul_nonneg (by norm_num) (K_pos hw).le) (sq_nonneg _)))

theorem lt_κ_add_k (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    4 / 5 * w < κ a b w + k a b w := by
  have hk := neg_cot_lt_k ha hb hw
  rw [← curvatureQuotient_k ha hb hw]
  exact (lt_curvatureQuotient_neg_cot hw).trans
    (strictMonoOn_curvatureQuotient hw self_mem_Ici hk.le hk)

theorem le_κ_add_k_iff (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    w ≤ κ a b w + k a b w ↔ 0 ≤ k a b w := by
  have hm := strictMonoOn_curvatureQuotient_of_pos hw
  have h := hm.le_iff_le (a := 0) (b := k a b w) (by simp) (one_add_mul_k_pos ha hb hw)
  rwa [curvatureQuotient_zero, curvatureQuotient_k ha hb hw] at h

theorem curvature_estimate (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 (π / 2)) :
    4 / 5 * w < κ a b w + k a b w ∧ (0 ≤ k a b w → w ≤ κ a b w + k a b w) := by
  have h : w ∈ Ioo 0 π := ⟨hw.1, hw.2.trans (half_lt_self pi_pos)⟩
  exact ⟨lt_κ_add_k ha hb h, (le_κ_add_k_iff ha hb h).mpr⟩

end DelaunayStretch.Wedge

namespace DelaunayStretch.DiskChain
open Wedge

theorem IsWedge.curvature_estimate {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)}
    (hw : C.IsWedge i) :
    let a := C.g i.castSucc
    let b := C.g i.succ
    let w := C.meanRailAngle i
    4 / 5 * w < κ a b w + k a b w ∧ (0 ≤ k a b w → w ≤ κ a b w + k a b w) := by
  obtain ⟨ha, hb⟩ := hw.chords_pos
  exact ⟨lt_κ_add_k ha hb hw.angle_mem, (le_κ_add_k_iff ha hb hw.angle_mem).mpr⟩

end DelaunayStretch.DiskChain
