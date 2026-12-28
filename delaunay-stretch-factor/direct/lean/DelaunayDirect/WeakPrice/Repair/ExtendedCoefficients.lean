module

public import DelaunayDirect.WeakPrice.Repair.RightAngleExtension
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set
open scoped NNReal

variable {W : ℝ}

def β (W : ℝ) := 1 - |W - 1|

def extendedX (W : ℝ) := x (β W)

def extendedCos (W : ℝ) := if W ≤ 1 then c (β W) else -c (β W)

theorem β_of_le (h : W ≤ 1) : β W = W := by
  rw [β, abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem β_of_ge (h : 1 ≤ W) : β W = 2 - W := by
  rw [β, abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem extendedX_of_le (h : W ≤ 1) : extendedX W = x W := by
  rw [extendedX, β_of_le h]

theorem extendedCos_of_le (h : W ≤ 1) : extendedCos W = c W := by
  rw [extendedCos, ite_eq_left h, β_of_le h]

theorem extendedCos_of_ge (h : 1 ≤ W) : extendedCos W = -c (2 - W) := by
  rcases h.eq_or_lt with rfl | h
  · rw [extendedCos_of_le le_rfl]
    norm_num [c]
  · rw [extendedCos, ite_eq_right h.not_ge, β_of_ge h.le]

theorem β_reflect (W : ℝ) : β (2 - W) = β W := by
  rw [β, β, show 2 - W - 1 = -(W - 1) by ring, abs_neg]

theorem extendedX_reflect (W : ℝ) : extendedX (2 - W) = extendedX W :=
  congrArg x (β_reflect W)

theorem extendedCos_reflect (W : ℝ) : extendedCos (2 - W) = -extendedCos W := by
  rcases le_total W 1 with h | h
  · rw [extendedCos_of_ge (show 1 ≤ 2 - W by linarith), sub_sub_cancel, extendedCos_of_le h]
  · rw [extendedCos_of_le (show 2 - W ≤ 1 by linarith), extendedCos_of_ge h, neg_neg]

theorem β_mem_Icc (h : W ∈ Icc (0 : ℝ) 2) : β W ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (abs_le.mpr ?_), sub_le_self _ (abs_nonneg _)⟩
  constructor <;> linarith only [h.1, h.2]

theorem abs_β_le_one (h : W ∈ Icc (0 : ℝ) 2) : |β W| ≤ 1 := by
  rw [abs_of_nonneg (β_mem_Icc h).1]
  exact (β_mem_Icc h).2

theorem x_sq_add_c_sq (W : ℝ) : x W ^ 2 + c W ^ 2 = 1 := by
  unfold x c
  field_simp
  ring

theorem abs_x_le_one (W : ℝ) : |x W| ≤ 1 :=
  abs_le_of_sq_le_sq (by linarith only [x_sq_add_c_sq W, sq_nonneg (c W)]) zero_le_one

theorem abs_c_le_one (W : ℝ) : |c W| ≤ 1 :=
  abs_le_of_sq_le_sq (by linarith only [x_sq_add_c_sq W, sq_nonneg (x W)]) zero_le_one

theorem abs_extendedX_le_one (W : ℝ) : |extendedX W| ≤ 1 :=
  abs_x_le_one (β W)

theorem abs_extendedCos_le_one (W : ℝ) : |extendedCos W| ≤ 1 := by
  unfold extendedCos
  split <;> simpa only [abs_neg] using abs_c_le_one (β W)

theorem lipschitzWith_β : LipschitzWith 1 β := by
  refine LipschitzWith.mk_one fun W W' => ?_
  rw [β, β, dist_sub_left]
  exact abs_dist_sub_le W W' 1

theorem hasDerivAt_x (W : ℝ) : HasDerivAt x (2 * c W / (1 + W ^ 2)) W := by
  have hW := hasDerivAt_id' W
  refine ((hW.const_mul 2).fun_div ((hW.pow 2).const_add 1) (by dsimp; positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, c]
  field_simp
  ring

theorem hasDerivAt_c (W : ℝ) : HasDerivAt c (-(2 * x W / (1 + W ^ 2))) W := by
  have hsq := (hasDerivAt_id' W).pow 2
  refine ((hsq.const_sub 1).fun_div (hsq.const_add 1) (by dsimp; positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, x]
  field_simp
  ring

private theorem angular_deriv_bound (W : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    ‖2 * y / (1 + W ^ 2)‖₊ ≤ 2 := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_two, abs_div, abs_mul,
    abs_of_nonneg zero_le_two, abs_of_pos (by positivity : 0 < 1 + W ^ 2)]
  exact (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg W))).trans
    (mul_le_of_le_one_right zero_le_two hy)

theorem lipschitzWith_x : LipschitzWith 2 x := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun W => (hasDerivAt_x W).differentiableAt)
  intro W
  rw [(hasDerivAt_x W).deriv]
  exact angular_deriv_bound W (abs_c_le_one W)

theorem lipschitzWith_c : LipschitzWith 2 c := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun W => (hasDerivAt_c W).differentiableAt)
  intro W
  rw [(hasDerivAt_c W).deriv, nnNorm_neg]
  exact angular_deriv_bound W (abs_x_le_one W)

theorem lipschitzWith_extendedX : LipschitzWith 2 extendedX := by
  change LipschitzWith 2 (x ∘ β)
  simpa only [mul_one] using lipschitzWith_x.comp lipschitzWith_β

theorem lipschitzWith_extendedCos : LipschitzWith 2 extendedCos := by
  apply lipschitzOnWith_univ.mp
  apply lipschitzOnWith_of_split (g := fun W => W) convex_univ continuous_id.continuousOn 1
  · refine LipschitzOnWith.of_dist_le_mul fun W hW W' hW' => ?_
    rw [extendedCos_of_le hW.2, extendedCos_of_le hW'.2]
    exact lipschitzWith_c.dist_le_mul W W'
  · refine LipschitzOnWith.of_dist_le_mul fun W hW W' hW' => ?_
    rw [extendedCos_of_ge hW.2, extendedCos_of_ge hW'.2, dist_neg_neg]
    simpa only [dist_sub_left] using lipschitzWith_c.dist_le_mul (2 - W) (2 - W')

def extendedR (W k : ℝ) (Y : Jet) :=
  extendedCos W * (Y.val - k * Y.d₂) + β W * Y.d₁

def extendedC (τ W k R : ℝ) (Y : Jet) :=
  G τ R Y - (1 + τ * R) * extendedR W k Y - τ * extendedCos W * v k R Y

theorem extendedC_of_le (h : W ≤ 1) (τ k R : ℝ) (Y : Jet) :
    extendedC τ W k R Y = C τ W k R Y := by
  rw [extendedC, extendedR, extendedCos_of_le h, β_of_le h, C]

theorem v_sharp (k R : ℝ) (Y : Jet) : v (-k) R Y.sharp = -v k R Y := by
  simp only [v, Jet.sharp]
  ring

theorem G_sharp (τ R : ℝ) (Y : Jet) : G τ R Y.sharp = G τ R Y := rfl

theorem extendedR_reflect (W k : ℝ) (Y : Jet) :
    extendedR (2 - W) (-k) Y.sharp = extendedR W k Y := by
  simp only [extendedR, extendedCos_reflect, β_reflect, Jet.sharp]
  ring

theorem extendedC_reflect (τ W k R : ℝ) (Y : Jet) :
    extendedC τ (2 - W) (-k) R Y.sharp = extendedC τ W k R Y := by
  rw [extendedC, G_sharp, extendedR_reflect, extendedCos_reflect, v_sharp, mul_neg τ,
    neg_mul_neg, extendedC]

def extendedConeExcess (τ p W k R : ℝ) (Y : Jet) : ℝ :=
  max (cone (extendedX W * v k R Y) (extendedC τ W k R Y) - extendedX W * p) 0

theorem extendedConeExcess_of_le (h : W ≤ 1) (τ p k R : ℝ) (Y : Jet) :
    extendedConeExcess τ p W k R Y = coneExcess τ p W k R Y := by
  rw [extendedConeExcess, extendedX_of_le h, extendedC_of_le h, coneExcess]

theorem extendedConeExcess_reflect (τ p W k R : ℝ) (Y : Jet) :
    extendedConeExcess τ p (2 - W) (-k) R Y.sharp = extendedConeExcess τ p W k R Y := by
  simp only [extendedConeExcess, extendedX_reflect, v_sharp, extendedC_reflect, cone, mul_neg, neg_sq]

end DelaunayDirect.WeakPrice.Repair
