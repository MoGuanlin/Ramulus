module

public import DelaunayDirect.WeakPrice.Equivalence.LocalComparison
public import DelaunayDirect.UpperDirect.TerminalRefinement
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set TerminalRefinement

variable {m : ℕ} {g σ τ e b : ℝ}

theorem kappa_pos (hm : 3 ≤ m) : 0 < kappa m :=
  lt_of_lt_of_le (by norm_num) (kappa_mem hm).1

theorem kappa_mul_le_chord (hm : 3 ≤ m) (hg : 0 ≤ g) (hle : g / 2 ≤ π / m) :
    kappa m * g ≤ chord 1 g := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp := div_pos pi_pos (zero_lt_one.trans_le hm')
  have ht := div_nonneg (div_nonneg hg zero_le_two) hp.le
  have hs := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
    ⟨hp.le, div_le_self pi_pos.le hm'⟩ (sub_nonneg.mpr ((div_le_one hp).mpr hle)) ht
    (sub_add_cancel _ _)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ hp.ne'] at hs
  calc
    _ = 2 * (g / 2 / (π / m) * sin (π / m)) := by unfold kappa; ring
    _ ≤ _ := by rw [chord, mul_one]; exact mul_le_mul_of_nonneg_left hs zero_le_two

end DelaunayDirect.SaturatedPrice
