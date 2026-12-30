module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace DelaunayDirect.SaturatedTrials.TightLeft

open Real Set

private theorem geometric_remainder (t : ℝ) :
    1 / (1 + t ^ 2) - (1 - t ^ 2 + t ^ 4 - t ^ 6) = t ^ 8 / (1 + t ^ 2) := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  field_simp
  ring

private noncomputable def arctanPoly (x : ℝ) := x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7

private theorem hasDerivAt_arctanPoly (t : ℝ) :
    HasDerivAt arctanPoly (1 - t ^ 2 + t ^ 4 - t ^ 6) t := by
  have h₃ := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3)
  have h₅ := h₃.add ((hasDerivAt_pow 5 t).div_const 5)
  apply (h₅.sub ((hasDerivAt_pow 7 t).div_const 7)).congr_deriv
  norm_num

private theorem continuous_remainder :
    Continuous (fun t : ℝ => t ^ 8 / (1 + t ^ 2)) := by
  fun_prop (disch := intro t; positivity)

private theorem arctan_sub_poly_eq_integral (x : ℝ) :
    arctan x - arctanPoly x = ∫ t in (0 : ℝ)..x, t ^ 8 / (1 + t ^ 2) := by
  have hd (t : ℝ) : HasDerivAt (fun y => arctan y - arctanPoly y) (t ^ 8 / (1 + t ^ 2)) t :=
    ((hasDerivAt_arctan t).sub (hasDerivAt_arctanPoly t)).congr_deriv (geometric_remainder t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (continuous_remainder.intervalIntegrable _ _)]
  simp [arctanPoly]

public theorem arctan_poly_lt {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 < arctan x := by
  change arctanPoly x < arctan x
  rw [← sub_pos, arctan_sub_poly_eq_integral]
  refine intervalIntegral.integral_pos hx continuous_remainder.continuousOn
    (fun t _ => by positivity) ⟨x, right_mem_Icc.mpr hx.le, ?_⟩
  exact div_pos (pow_pos hx _) (by positivity)

public theorem arctan_sum_eq_pi_div_four :
    arctan (1 / 2) + arctan (1 / 3) = π / 4 := by
  rw [arctan_add (by norm_num), ← arctan_one]
  norm_num

private theorem poly_sum_lower :
    157 / 200 < arctanPoly (1 / 2) + arctanPoly (1 / 3) := by
  norm_num [arctanPoly]

public theorem pi_lower : 314 / 100 < π := by
  have h : 157 / 200 < π / 4 := calc
    157 / 200 < arctanPoly (1 / 2) + arctanPoly (1 / 3) := poly_sum_lower
    _ < arctan (1 / 2) + arctan (1 / 3) :=
      add_lt_add (arctan_poly_lt (by norm_num)) (arctan_poly_lt (by norm_num))
    _ = π / 4 := arctan_sum_eq_pi_div_four
  linarith only [h]

public theorem split_angle_mem : (3 : ℝ) / 5 ∈ Ioo 0 (π / 2) :=
  ⟨by norm_num, by linarith only [pi_lower]⟩

public theorem sin_split_mem : sin (3 / 5) ∈ Ioo (56 / 100) (57 / 100) := by
  have hx := split_angle_mem.1
  constructor
  · calc
      (56 : ℝ) / 100 < 3 / 5 - (3 / 5) ^ 3 / 6 := by norm_num
      _ < sin (3 / 5) := by
        convert sum_lt_sin_of_pos hx (n := 2) (by decide) (by decide) using 1
        norm_num [Finset.sum_range_succ]
  · calc
      sin (3 / 5) < 3 / 5 - (3 / 5) ^ 3 / 6 + (3 / 5) ^ 5 / 120 :=
        sin_lt_sub_cube_add_pow_five hx
      _ < 57 / 100 := by norm_num

public theorem cos_split_mem : cos (3 / 5) ∈ Ioo (82 / 100) (83 / 100) := by
  have hx := split_angle_mem.1.ne'
  constructor
  · calc
      (82 : ℝ) / 100 = 1 - (3 / 5) ^ 2 / 2 := by norm_num
      _ < cos (3 / 5) := by
        convert sum_lt_cos hx (n := 2) (by decide) (by decide) using 1
        norm_num [Finset.sum_range_succ]
  · calc
      cos (3 / 5) < 1 - (3 / 5) ^ 2 / 2 + (3 / 5) ^ 4 / 24 :=
        cos_lt_one_sub_sq_div_two_add_pow_four hx
      _ < 83 / 100 := by norm_num

public theorem cot_split_lt_ratio : cot (3 / 5) < 83 / 56 := by
  rw [cot_eq_cos_div_sin]
  calc
    cos (3 / 5) / sin (3 / 5) < (83 / 100) / (56 / 100) :=
      div_lt_div₀ cos_split_mem.2 sin_split_mem.1.le (by norm_num) (by norm_num)
    _ = 83 / 56 := by norm_num

public theorem cot_split_lt : cot (3 / 5) < π - 3 / 5 - 1 := by
  calc
    cot (3 / 5) < 83 / 56 := cot_split_lt_ratio
    _ < 314 / 100 - 3 / 5 - 1 := by norm_num
    _ < π - 3 / 5 - 1 := sub_lt_sub_right (sub_lt_sub_right pi_lower _) _

public theorem split_gap_lower :
    314 / 100 - 3 / 5 - 57 / 100 < π - 3 / 5 - sin (3 / 5) :=
  sub_lt_sub (sub_lt_sub_right pi_lower _) sin_split_mem.2

public theorem split_product_gt :
    8 / 5 < cos (3 / 5) * (π - 3 / 5 - sin (3 / 5)) := by
  have hgap : 0 < (314 : ℝ) / 100 - 3 / 5 - 57 / 100 := by norm_num
  calc
    (8 : ℝ) / 5 < 82 / 100 * (314 / 100 - 3 / 5 - 57 / 100) := by norm_num
    _ < cos (3 / 5) * (π - 3 / 5 - sin (3 / 5)) :=
      mul_lt_mul_of_pos_of_nonneg cos_split_mem.1.le split_gap_lower
        (by norm_num) (hgap.trans split_gap_lower).le

end DelaunayDirect.SaturatedTrials.TightLeft
