module

public import DelaunayStretch.NumericInterface.RailResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Calibration

namespace Calibration

theorem terminalControls_subset_coarse : terminalControls ⊆ Ioo (7 / 10) (29 / 40) :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

theorem twoWing_residual_bounds_of_error {h ψ E : ℝ} (hh : 0 < h)
    (hψ : ψ ∈ Ioo (-3 / 1000 : ℝ) (-1 / 400))
    (herr : |E - 2 * h * ψ| < h / 10 ^ 6) :
    E ∈ Ioo (-6001 / 10 ^ 6 * h) (-4999 / 10 ^ 6 * h) ∧ -4999 / 10 ^ 6 * h < 0 := by
  have hp := mul_pos zero_lt_two hh
  obtain ⟨hl, hu⟩ := abs_lt.mp herr
  refine ⟨⟨?_, ?_⟩, mul_neg_of_neg_of_pos (by norm_num) hh⟩
  · linarith only [hl, mul_lt_mul_of_pos_left hψ.1 hp]
  · linarith only [hu, mul_lt_mul_of_pos_left hψ.2 hp]

end Calibration

namespace LowerNumericCertificate

variable {R : ODERootData} (C : LowerNumericCertificate R) {a z : ℝ}
  {n : ℕ} {H X Y H' X' Y' : ℝ}
include C

theorem restart_terminal_control_mem (he : |z - R.queryHeight R.q| ≤ 3 / 1250000000) :
    terminalControl R.q z ∈ Ioo 0.712665 0.712667 := by
  obtain ⟨hq, hz⟩ := C.restart_terminal_box (he.trans (by norm_num))
  exact (terminalControl_mem_iff hq hz (by norm_num) (by norm_num)).mpr
    (C.terminal_trial_check z he)

theorem terminal_residual_mem (ha : a ∈ terminalControls) :
    terminalA a - R.f R.q - R.U_star * terminalJ R.q a ∈ Ioo (-3 / 1000 : ℝ) (-1 / 400) :=
  C.terminal_residual_check R.U_star ⟨R.U_bracket.1.le, R.U_bracket.2.le⟩ a ha

theorem restart_terminal_residual_mem (he : |z - R.queryHeight R.q| ≤ 3 / 1250000000) :
    terminalK R.U_star R.q (terminalControl R.q z) - R.f R.q ∈
      Ioo (-3 / 1000 : ℝ) (-1 / 400) := by
  rw [terminalK, sub_right_comm]
  exact C.terminal_residual_mem (Ioo_subset_Icc_self (C.restart_terminal_control_mem he))

theorem reference_terminal_residual_mem :
    R.referenceTerminalResidual ∈ Ioo (-3 / 1000 : ℝ) (-1 / 400) :=
  C.restart_terminal_residual_mem (by norm_num)

theorem twoWing_residual_bounds
    (hbal : H - R.U_star * X = R.D * R.f (-R.D) - R.cycleWidth n * R.f R.q)
    (href : R.y₀ - Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q)
    (hH : |H' - H| ≤ freezeBudget n (R.cycleWidth n))
    (hX : |X' - X| ≤ freezeBudget n (R.cycleWidth n))
    (hY : |Y' - Y| ≤ freezeBudget n (R.cycleWidth n)) :
    R.twoWingMean n H' Y' - R.U_star * R.twoWingSpan n X' Y' ∈
      Ioo (-6001 / 10 ^ 6 * R.cycleWidth n) (-4999 / 10 ^ 6 * R.cycleWidth n) ∧
      -4999 / 10 ^ 6 * R.cycleWidth n < 0 :=
  twoWing_residual_bounds_of_error (R.cycleWidth_pos n) C.reference_terminal_residual_mem
    (C.twoWing_residual_error_lt hbal href hH hX hY)

end LowerNumericCertificate
end DelaunayStretch
