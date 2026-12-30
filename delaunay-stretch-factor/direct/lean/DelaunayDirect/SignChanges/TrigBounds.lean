module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Tactic.FieldSimp

public section
namespace DelaunayDirect.SignChanges
open Real Set

lemma sin_mul_tan_half {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    sin x * tan (x / 2) = 1 - cos x := by
  have hp : 0 < cos (x / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.1, hx.2]⟩
  have hs := sin_two_mul (x / 2)
  have hc := cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hs hc
  rw [tan_eq_sin_div_cos, hs, hc]
  field_simp
  ring

lemma corner_cos_lower {x : ℝ} (hx : |x| ≤ 1 / 1000) : 49 / 100 * x ^ 2 ≤ 1 - cos x := by
  have hsq := sq_le_sq.mpr (hx.trans (le_abs_self _))
  nlinarith only [cos_le_one_sub_sq_div_two_add_pow_four x, sq_nonneg x,
    mul_le_mul_of_nonneg_right hsq (sq_nonneg x)]

end DelaunayDirect.SignChanges
