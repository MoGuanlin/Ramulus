module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace DelaunayDirect.MinimalFailure
open Real

public theorem section_bound {a V : ℝ} (hV : 159 / 100 ≤ V) (ha : 0 ≤ a) (hb : a ≤ π) (α : ℝ) :
    π ≤ 2 * (V * sin a) + |α - a| + |α + a - π| := by
  have bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π / 2) : x ≤ V * sin x := by
    have h := mul_le_sin hx hx'
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h
    have hv : π ≤ 2 * V := by linarith [pi_lt_d2]
    nlinarith [mul_le_mul_of_nonneg_right hv (sin_nonneg_of_nonneg_of_le_pi hx (by linarith))]
  rcases le_total a (π / 2) with h | h
  · linarith [bound a ha h, le_abs_self (α - a), neg_le_abs (α + a - π)]
  · have b := bound (π - a) (by linarith) (by linarith)
    rw [sin_pi_sub] at b
    linarith [neg_le_abs (α - a), le_abs_self (α + a - π)]

end DelaunayDirect.MinimalFailure
