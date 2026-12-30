module

public import DelaunayChains.LimitFigure.UnitDir
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayChains.LimitFigure

open Real Set
open Complex (I)
open scoped InnerProductSpace

theorem inner_unitDir (z : ℂ) (s : ℝ) :
    ⟪z, unitDir s⟫_ℝ = (z * unitDir (-s)).re := by
  rw [real_inner_comm, Complex.inner, conj_unitDir]

theorem inner_unitDir_unitDir (x s : ℝ) :
    ⟪unitDir x, unitDir s⟫_ℝ = cos (x - s) := by
  rw [inner_unitDir, ← unitDir_add, unitDir_re, sub_eq_add_neg]

theorem inner_I_mul_unitDir (v x s : ℝ) :
    ⟪I * v * unitDir x, unitDir s⟫_ℝ = v * sin (s - x) := by
  rw [inner_unitDir, mul_assoc, ← unitDir_add, mul_assoc, mul_comm I, Complex.mul_I_re,
    Complex.im_ofReal_mul, unitDir_im, ← mul_neg, ← sin_neg, ← sub_eq_add_neg, neg_sub]

theorem inner_neg_I_mul_unitDir (v x s : ℝ) :
    ⟪-I * v * unitDir x, unitDir s⟫_ℝ = v * sin (x - s) := by
  rw [neg_mul, neg_mul, inner_neg_left, inner_I_mul_unitDir, ← mul_neg, ← sin_neg, neg_sub]

theorem sin_arcsin_add_pos {u d : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hd : |d| ≤ u) :
    0 < sin (arcsin u + d) := by
  have hp := sin_lt (arcsin_pos.mpr hu.1)
  rw [sin_arcsin (neg_one_lt_zero.trans hu.1).le hu.2.le] at hp
  exact sin_pos_of_pos_of_lt_pi (by linarith [(abs_le.mp hd).1])
    (by linarith [arcsin_le_pi_div_two u, (abs_le.mp hd).2, hu.2, one_le_pi_div_two])

theorem strictMonoOn_projection {a g s : ℝ} {f v : ℝ → ℂ}
    (hd : ∀ x ∈ Icc a g, HasDerivWithinAt f (v x) (Icc a g) x)
    (hv : ∀ x ∈ Icc a g, 0 < ⟪v x, unitDir s⟫_ℝ) :
    StrictMonoOn (fun x => ⟪f x, unitDir s⟫_ℝ) (Icc a g) := by
  have h (x : ℝ) (hx : x ∈ Icc a g) :
      HasDerivWithinAt (fun u => ⟪f u, unitDir s⟫_ℝ) ⟪v x, unitDir s⟫_ℝ (Icc a g) x := by
    simpa only [inner_zero_right, zero_add] using
      (hd x hx).inner ℝ (hasDerivWithinAt_const x (Icc a g) (unitDir s))
  exact strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => ⟪v x, unitDir s⟫_ℝ)
    (convex_Icc a g) (fun x hx => (h x hx).continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).mono interior_subset)
    (fun x hx => hv x (interior_subset hx))

end DelaunayChains.LimitFigure
