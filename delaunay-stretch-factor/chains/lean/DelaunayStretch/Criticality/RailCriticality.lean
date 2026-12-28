module

public import DelaunayStretch.Criticality.WedgeOvershoot
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set Side

theorem sqrt_two_lt_pi_div_two : √2 < π / 2 :=
  sqrt_two_lt_three_halves.trans (div_lt_div_of_pos_right pi_gt_three zero_lt_two)

theorem sqrt_two_lt_R_n {m : ℕ} (hm : 1 ≤ m) : √2 < R_n m :=
  sqrt_two_lt_pi_div_two.trans_le (pi_div_two_le_R_n hm (bddAbove_chainRatios m))

namespace Wedge

variable {a b w : ℝ}

theorem k_eq_J_sub_one_div (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    k a b w = (J a b w - 1) / w := by
  rw [J_eq ha hb hw, add_sub_cancel_left, mul_div_cancel_left₀ _ hw.1.ne']

theorem k_neg_of_J_lt_one (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hj : J a b w < 1) : k a b w < 0 := by
  rw [k_eq_J_sub_one_div ha hb hw]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hj) hw.1

theorem lt_pi_div_two_of_k_neg (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hk : k a b w < 0) : w < π / 2 := by
  by_contra! h
  have hc := cos_nonpos_of_pi_div_two_le_of_le h
    (hw.2.le.trans (le_add_of_nonneg_right pi_div_two_pos.le))
  have hcot : cot w ≤ 0 := by
    rw [cot_eq_cos_div_sin]
    exact div_nonpos_of_nonpos_of_nonneg hc (sin_pos_of_mem_Ioo hw).le
  exact (neg_nonneg.mpr hcot).not_gt ((neg_cot_lt_k ha hb hw).trans hk)

theorem acute_of_J_lt_one (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hj : J a b w < 1) : w ∈ Ioo 0 (π / 2) :=
  ⟨hw.1, lt_pi_div_two_of_k_neg ha hb hw (k_neg_of_J_lt_one ha hb hw hj)⟩

theorem lt_div_add_four_fifths_mul {q : ℝ} (hq : q ∈ Icc 0 1) (hw : 0 < w) :
    q < q / w + 4 / 5 * w := by
  have h : q * (w - 1) ≤ w ^ 2 / 4 := by
    calc
      _ ≤ q * (w ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (w - 2)]) hq.1
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hq.2
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hw]
  linarith only [h, sq_pos_of_pos hw]

theorem one_sub_J_div_add_lt_κ (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hj : J a b w < 1) : (1 - J a b w) / w + 4 / 5 * w < κ a b w := by
  have h := (curvature_estimate ha hb (acute_of_J_lt_one ha hb hw hj)).1
  rw [← neg_sub (J a b w) 1, neg_div, ← k_eq_J_sub_one_div ha hb hw]
  linarith only [h]

theorem one_sub_J_lt_κ (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hj : J a b w < 1) : 1 - J a b w < κ a b w := by
  have hq : 1 - J a b w ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr hj.le, sub_le_self _ (J_pos ha hb hw).le⟩
  exact (lt_div_add_four_fifths_mul hq hw.1).trans (one_sub_J_div_add_lt_κ ha hb hw hj)

theorem J_mul_κ_gt_of_J_lt_one (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hj : J a b w < 1) : J a b w * (1 - J a b w) < J a b w * κ a b w :=
  mul_lt_mul_of_pos_left (one_sub_J_lt_κ ha hb hw hj) (J_pos ha hb hw)

theorem normalized_curvature_gt {ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    (hj : J a b w ∈ Ioo 0 1) (hρ : √2 ≤ ρ) :
    J a b w * (1 - J a b w) / √(ρ ^ 2 - 1) < J a b w * κ a b w := by
  have hden : 1 ≤ √(ρ ^ 2 - 1) := by
    rw [le_sqrt' zero_lt_one]
    linarith only [(sqrt_le_iff.mp hρ).2]
  exact (div_le_self (mul_nonneg hj.1.le (sub_nonneg.mpr hj.2.le)) hden).trans_lt
    (J_mul_κ_gt_of_J_lt_one ha hb hw hj.2)

end Wedge
end DelaunayStretch
