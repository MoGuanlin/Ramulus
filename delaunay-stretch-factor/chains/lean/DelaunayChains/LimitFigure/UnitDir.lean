module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.LimitFigure

open Real Set
open Complex (I)
open scoped ComplexConjugate

def unitDir (x : ℝ) : ℂ := Complex.exp (x * I)

@[simp] theorem unitDir_re (x : ℝ) : (unitDir x).re = cos x := Complex.exp_ofReal_mul_I_re _
@[simp] theorem unitDir_im (x : ℝ) : (unitDir x).im = sin x := Complex.exp_ofReal_mul_I_im _
@[simp] theorem norm_unitDir (x : ℝ) : ‖unitDir x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem unitDir_add (x y : ℝ) : unitDir (x + y) = unitDir x * unitDir y := by
  rw [unitDir, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

@[simp] theorem conj_unitDir (x : ℝ) : conj (unitDir x) = unitDir (-x) := by
  simp [unitDir, ← Complex.exp_conj]

theorem unitDir_chord (x y : ℝ) :
    unitDir (x + y) - unitDir (x - y) = 2 * I * sin y * unitDir x := by
  rw [sub_eq_add_neg x, unitDir_add, unitDir_add, ← mul_sub, mul_comm]
  congr 1
  rw [unitDir, unitDir, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    cos_neg, sin_neg, Complex.ofReal_neg]
  ring

theorem hasDerivAt_unitDir (x : ℝ) : HasDerivAt unitDir (I * unitDir x) x := by
  refine ((hasDerivAt_id' x).ofReal_comp.mul_const I).cexp.congr_deriv ?_
  rw [Complex.ofReal_one, one_mul, mul_comm]
  rfl

theorem hasDerivWithinAt_conj {f : ℝ → ℂ} {v : ℂ} {s : Set ℝ} {x : ℝ}
    (hd : HasDerivWithinAt f v s x) :
    HasDerivWithinAt (fun u => conj (f u)) (conj v) s x := hd.star

theorem hasDerivWithinAt_arcsin_comp {t : ℝ → ℝ} {x d : ℝ} {s : Set ℝ}
    (ht : t x ∈ Ioo (-1 : ℝ) 1) (hd : HasDerivWithinAt t d s x) :
    HasDerivWithinAt (fun u => arcsin (t u)) (d / √(1 - t x ^ 2)) s x := by
  refine ((hasDerivAt_arcsin ht.1.ne' ht.2.ne).comp_hasDerivWithinAt x hd).congr_deriv ?_
  rw [one_div, mul_comm, div_eq_mul_inv]

end DelaunayChains.LimitFigure
