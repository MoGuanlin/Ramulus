module

public import DelaunayDirect.WeakPrice.Equivalence.PolygonComparison
public import DelaunayDirect.WeakPrice.Equivalence.SaturatedTrace
public import DelaunayDirect.WeakPrice.Equivalence.TraceGaps
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap TerminalRefinement

variable {m : ℕ} {P k σ τ a e b r s : ℝ} {f : ℝ → ℝ → ℝ → ℝ}

theorem circleMap_sub_eq_chordMark (φ a : ℝ) :
    circleMap 0 1 (a - φ) = chordMark φ a 1 := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, chordMark, Z_eq_exp_sub,
    sub_self, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero, ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add, neg_add_eq_sub]

theorem circleMap_turn_sub_eq_chordMark (φ a : ℝ) :
    circleMap 0 1 (2 * π - a - φ) = chordMark φ a (-1) := by
  rw [show 2 * π - a - φ = -a - φ + 2 * π by ring, periodic_circleMap,
    circleMap_sub_eq_chordMark]
  simp [chordMark, Z]

theorem lineMap_chordMark (φ a r s t : ℝ) :
    lineMap (chordMark φ a r) (chordMark φ a s) t = chordMark φ a (lineMap r s t) := by
  apply mul_left_cancel₀ (Complex.exp_ne_zero (φ * Complex.I))
  simp only [lineMap_apply_module, mul_add, Algebra.mul_smul_comm, exp_mul_chordMark_self]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, Z_re, smul_eq_mul]
    ring
  · simp only [Complex.add_im, Complex.smul_im, Z_im, smul_eq_mul]
    ring

theorem lineMap_traceChord (φ a r : ℝ) :
    lineMap (circleMap 0 1 (2 * π - a - φ)) (circleMap 0 1 (a - φ)) ((1 + r) / 2) =
      chordMark φ a r := by
  rw [circleMap_turn_sub_eq_chordMark, circleMap_sub_eq_chordMark, lineMap_chordMark,
    lineMap_apply_ring]
  congr 1
  ring

end DelaunayDirect.SaturatedPrice
