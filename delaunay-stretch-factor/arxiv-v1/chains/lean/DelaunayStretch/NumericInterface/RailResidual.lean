module

public import DelaunayStretch.NumericInterface.RailTerminalCost
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Calibration

namespace ODERootData

variable (R : ODERootData) {n : ℕ} {H X Y H' X' Y' : ℝ}

def twoWingMean (n : ℕ) (H' Y' : ℝ) : ℝ :=
  2 * R.D + 2 * (H' + R.cycleWidth n * terminalA (R.frozenTerminalControl n Y'))

def twoWingSpan (n : ℕ) (X' Y' : ℝ) : ℝ :=
  2 * (R.D * sin R.D + X' + R.cycleWidth n * terminalJ R.q (R.frozenTerminalControl n Y'))

def frozenTerminalResidual (n : ℕ) (Y' : ℝ) : ℝ :=
  terminalK R.U_star R.q (R.frozenTerminalControl n Y') - R.f R.q

theorem frozenTerminalResidual_sub (n : ℕ) (Y' : ℝ) :
    R.frozenTerminalResidual n Y' - R.referenceTerminalResidual =
      terminalK R.U_star R.q (R.frozenTerminalControl n Y') -
        terminalK R.U_star R.q R.referenceTerminalControl :=
  sub_sub_sub_cancel_right _ _ _

theorem root_balance :
    R.D + R.D * R.f (-R.D) - R.U_star * (R.D * sin R.D) = 0 := by
  rw [R.f_start]
  ring

theorem twoWing_residual_frozen
    (hbal : H - R.U_star * X = R.D * R.f (-R.D) - R.cycleWidth n * R.f R.q) :
    R.twoWingMean n H' Y' - R.U_star * R.twoWingSpan n X' Y' =
      2 * R.cycleWidth n * R.frozenTerminalResidual n Y' +
        2 * ((H' - H) - R.U_star * (X' - X)) := by
  rw [twoWingMean, twoWingSpan, frozenTerminalResidual, terminalK]
  linear_combination 2 * hbal + 2 * R.root_balance

theorem twoWing_residual_frozen_error
    (hbal : H - R.U_star * X = R.D * R.f (-R.D) - R.cycleWidth n * R.f R.q)
    (hH : |H' - H| ≤ freezeBudget n (R.cycleWidth n))
    (hX : |X' - X| ≤ freezeBudget n (R.cycleWidth n)) :
    |(R.twoWingMean n H' Y' - R.U_star * R.twoWingSpan n X' Y') -
      2 * R.cycleWidth n * R.frozenTerminalResidual n Y'| ≤
        26 / 5 * freezeBudget n (R.cycleWidth n) := by
  rw [R.twoWing_residual_frozen hbal, add_sub_cancel_left, abs_mul, abs_two]
  have hx : |R.U_star * (X' - X)| ≤ 8 / 5 * freezeBudget n (R.cycleWidth n) := by
    rw [abs_mul]
    exact mul_le_mul R.abs_U_star_le hX (abs_nonneg _) (by norm_num)
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hH hx))
    zero_le_two).trans_eq (by ring)

end ODERootData

namespace Calibration

theorem freezeBudget_eq_fraction (n : ℕ) (h : ℝ) :
    freezeBudget n h = 3 / 1250000000 * h := by
  rw [freezeBudget_eq]
  norm_num

theorem twoWing_error_budget (n : ℕ) (h : ℝ) :
    26 / 5 * freezeBudget n h + 2 * h * (3 / 11875000) = 30741 / 59375000000 * h := by
  calc
    _ = (26 / 5 * (3 / 1250000000) + 40 * (100 / 19) * (3 / 1250000000)) * h := by
      rw [freezeBudget_eq_fraction]
      ring
    _ = _ := by norm_num

theorem twoWing_error_budget_lt {h : ℝ} (hh : 0 < h) :
    30741 / 59375000000 * h < h / 10 ^ 6 := by
  rw [div_eq_mul_one_div h, mul_comm h]
  exact mul_lt_mul_of_pos_right (by norm_num) hh

end Calibration

namespace LowerNumericCertificate

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ} {H X Y H' X' Y' : ℝ}
include C

theorem twoWing_terminal_error
    (href : R.y₀ - Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q)
    (hY : |Y' - Y| ≤ freezeBudget n (R.cycleWidth n)) :
    |2 * R.cycleWidth n * R.frozenTerminalResidual n Y' -
      2 * R.cycleWidth n * R.referenceTerminalResidual| ≤
        2 * R.cycleWidth n * (3 / 11875000) := by
  have hp := mul_pos zero_lt_two (R.cycleWidth_pos n)
  rw [← mul_sub, abs_mul, abs_of_pos hp, R.frozenTerminalResidual_sub]
  exact mul_le_mul_of_nonneg_left (C.frozen_terminal_cost_error href hY) hp.le

theorem twoWing_residual_error
    (hbal : H - R.U_star * X = R.D * R.f (-R.D) - R.cycleWidth n * R.f R.q)
    (href : R.y₀ - Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q)
    (hH : |H' - H| ≤ freezeBudget n (R.cycleWidth n))
    (hX : |X' - X| ≤ freezeBudget n (R.cycleWidth n))
    (hY : |Y' - Y| ≤ freezeBudget n (R.cycleWidth n)) :
    |(R.twoWingMean n H' Y' - R.U_star * R.twoWingSpan n X' Y') -
      2 * R.cycleWidth n * R.referenceTerminalResidual| ≤
        30741 / 59375000000 * R.cycleWidth n := by
  rw [← twoWing_error_budget n]
  exact (abs_sub_le _ (2 * R.cycleWidth n * R.frozenTerminalResidual n Y') _).trans
    (add_le_add (R.twoWing_residual_frozen_error hbal hH hX) (C.twoWing_terminal_error href hY))

theorem twoWing_residual_error_lt
    (hbal : H - R.U_star * X = R.D * R.f (-R.D) - R.cycleWidth n * R.f R.q)
    (href : R.y₀ - Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q)
    (hH : |H' - H| ≤ freezeBudget n (R.cycleWidth n))
    (hX : |X' - X| ≤ freezeBudget n (R.cycleWidth n))
    (hY : |Y' - Y| ≤ freezeBudget n (R.cycleWidth n)) :
    |(R.twoWingMean n H' Y' - R.U_star * R.twoWingSpan n X' Y') -
      2 * R.cycleWidth n * R.referenceTerminalResidual| < R.cycleWidth n / 10 ^ 6 :=
  (C.twoWing_residual_error hbal href hH hX hY).trans_lt
    (twoWing_error_budget_lt (R.cycleWidth_pos n))

end LowerNumericCertificate
end DelaunayStretch
