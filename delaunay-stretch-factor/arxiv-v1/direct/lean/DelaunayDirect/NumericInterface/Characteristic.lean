module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.ODE

open Real

def c (x : ℝ) : ℝ := √(1 - x ^ 2)

def F (U z x : ℝ) : ℝ := (1 - U * x * cos z) / c x + U * c x * sin z

def Fx (U z x : ℝ) : ℝ :=
  (x - U * cos z - U * x * (1 - x ^ 2) * sin z) / c x ^ 3

def Fz (U z x : ℝ) : ℝ := U * (x * sin z / c x + c x * cos z)

def denom (U z x : ℝ) : ℝ :=
  1 + 2 * x ^ 2 - U * (3 * x * cos z + (1 - x ^ 2) * sin z)

def G (U z x : ℝ) : ℝ :=
  (1 - x ^ 2) * (1 - U * (x * cos z + sin z)) / denom U z x

def f (U : ℝ) (σ : ℝ → ℝ) (z : ℝ) : ℝ := F U z (σ z) - σ z * Fx U z (σ z)

def slope (U : ℝ) (σ : ℝ → ℝ) (z : ℝ) : ℝ := -Fx U z (σ z)

variable {x z a dz dx U : ℝ} {Z X σ : ℝ → ℝ}

theorem radicand_pos (hx : |x| < 1) : 0 < 1 - x ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr hx)

theorem c_pos (hx : |x| < 1) : 0 < c x := sqrt_pos.mpr (radicand_pos hx)

theorem c_sq (hx : |x| < 1) : c x ^ 2 = 1 - x ^ 2 := sq_sqrt (radicand_pos hx).le

theorem hasDerivAt_c (hx : |x| < 1) : HasDerivAt c (-x / c x) x := by
  refine ((((hasDerivAt_id' x).fun_pow 2).const_sub 1).sqrt
    (radicand_pos hx).ne').congr_deriv ?_
  simp only [c, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

theorem hasDerivAt_F_path (U : ℝ) (hZ : HasDerivAt Z dz a) (hX : HasDerivAt X dx a)
    (hx : |X a| < 1) :
    HasDerivAt (fun u => F U (Z u) (X u))
      (Fz U (Z a) (X a) * dz + Fx U (Z a) (X a) * dx) a := by
  have hc := (hasDerivAt_c hx).comp a hX
  have hn := ((hX.const_mul U).fun_mul hZ.cos).const_sub 1
  refine ((hn.fun_div hc (c_pos hx).ne').fun_add
    ((hc.const_mul U).fun_mul hZ.sin)).congr_deriv ?_
  simp only [Function.comp_apply, Fx, Fz]
  have h := c_sq hx
  field_simp [(c_pos hx).ne']
  grind only

theorem hasDerivAt_F_x (U z : ℝ) (hx : |x| < 1) :
    HasDerivAt (F U z) (Fx U z x) x := by
  simpa using hasDerivAt_F_path U (hasDerivAt_const x z) (hasDerivAt_id' x) hx

theorem hasDerivAt_Fx_path (U : ℝ) (hZ : HasDerivAt Z dz a) (hX : HasDerivAt X dx a)
    (hx : |X a| < 1) :
    HasDerivAt (fun u => Fx U (Z u) (X u))
      (U * (sin (Z a) - X a * (1 - X a ^ 2) * cos (Z a)) / c (X a) ^ 3 * dz +
        denom U (Z a) (X a) / c (X a) ^ 5 * dx) a := by
  have hc := (hasDerivAt_c hx).comp a hX
  have hw := (hX.fun_pow 2).const_sub 1
  have hn := (hX.fun_sub (hZ.cos.const_mul U)).fun_sub
    (((hX.const_mul U).fun_mul hw).fun_mul hZ.sin)
  refine (hn.fun_div (hc.fun_pow 3) (pow_ne_zero _ (c_pos hx).ne')).congr_deriv ?_
  simp only [Function.comp_apply, denom, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have h := c_sq hx
  field_simp [(c_pos hx).ne']
  grind only

theorem hasDerivAt_Fx_x (U z : ℝ) (hx : |x| < 1) :
    HasDerivAt (Fx U z) (denom U z x / c x ^ 5) x := by
  simpa using hasDerivAt_Fx_path U (hasDerivAt_const x z) (hasDerivAt_id' x) hx

theorem hasDerivAt_slope (hσ : HasDerivAt σ (G U z (σ z)) z)
    (hx : |σ z| < 1) (hx₀ : σ z ≠ 0) (hd : denom U z (σ z) ≠ 0) :
    HasDerivAt (slope U σ) ((slope U σ z - Fz U z (σ z)) / σ z) z := by
  refine (hasDerivAt_Fx_path U (hasDerivAt_id' z) hσ hx).neg.congr_deriv ?_
  simp only [slope, Fx, Fz, G]
  have h := c_sq hx
  field_simp [(c_pos hx).ne']
  grind only

theorem hasDerivAt_f (hσ : HasDerivAt σ (G U z (σ z)) z)
    (hx : |σ z| < 1) (hx₀ : σ z ≠ 0) (hd : denom U z (σ z) ≠ 0) :
    HasDerivAt (f U σ) (slope U σ z) z := by
  have hFx := (hasDerivAt_slope hσ hx hx₀ hd).fun_neg
  simp only [slope, neg_neg] at hFx
  refine ((hasDerivAt_F_path U (hasDerivAt_id' z) hσ hx).fun_sub
    (hσ.fun_mul hFx)).congr_deriv ?_
  simp only [slope]
  field_simp
  ring

end DelaunayDirect.ODE
