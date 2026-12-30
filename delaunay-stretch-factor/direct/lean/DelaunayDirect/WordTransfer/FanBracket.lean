module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

public section

namespace DelaunayDirect.WordTransfer.FanBracket

open Real

noncomputable section

def lo : ℝ := 73908513321516064165531208767387340401341175890075 / 10 ^ 50

def hi : ℝ := lo + 1 / 10 ^ 50

theorem bounds : 7 / 10 < lo ∧ lo < hi ∧ hi < 75 / 100 := by
  norm_num [hi, lo]

theorem lo_lt_cos : lo < cos lo := by
  refine lt_trans ?_ (sum_lt_cos (x := lo) (by norm_num [lo]) (n := 20)
    (by decide) (by decide))
  norm_num [lo, Finset.sum_range_succ]

theorem cos_hi_lt : cos hi < hi := by
  refine lt_trans (cos_lt_sum (x := hi) (by norm_num [hi, lo]) (n := 21)
    (by decide) (by decide)) ?_
  norm_num [hi, lo, Finset.sum_range_succ]

theorem pi_bounds : 314159 / 100000 < π ∧ π < 314160 / 100000 := by
  exact ⟨lt_trans (by norm_num) pi_gt_d6, pi_lt_d6.trans (by norm_num)⟩

theorem sin_left_gt : 7 / 10 < sin (82 / 100) :=
  lt_trans (by norm_num) (sin_gt_sub_cube (by norm_num))

theorem cos_right_gt : 7 / 10 < cos (75 / 100) :=
  lt_of_lt_of_le (by norm_num) one_sub_sq_div_two_le_cos

theorem sin_entrance_gt : 9 / 10 < sin (14 / 10) :=
  lt_trans (by norm_num) (sin_gt_sub_cube (by norm_num))

end

end DelaunayDirect.WordTransfer.FanBracket
