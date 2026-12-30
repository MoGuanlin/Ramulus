module

public import DelaunayStretch.NumericInterface.RailTerminal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set

namespace Calibration

variable {θ a b h z U : ℝ}

theorem terminal_d_mem (ha : a ∈ coarseTerminalControls) : d a ∈ Ioo (2 / 3 : ℝ) 1 := by
  have hp := (coarseTerminalControls_subset ha).1
  exact ⟨lt_sqrt_of_sq_lt (by linarith only [pow_le_pow_left₀ hp.le ha.2 2]),
    (sqrt_lt' zero_lt_one).mpr (by nlinarith only [hp])⟩

theorem terminal_arcsin_mem (ha : a ∈ coarseTerminalControls) : arcsin a ∈ Ioo a 1 := by
  obtain ⟨hp, hu⟩ := coarseTerminalControls_subset ha
  constructor
  · exact (lt_arcsin_iff_sin_lt' ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩).mpr
      (sin_lt hp)
  · apply (arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩).mpr
    exact ha.2.trans_lt (lt_trans (by norm_num) (sin_gt_sub_cube zero_lt_one))

theorem terminalA_mem (ha : a ∈ coarseTerminalControls) : terminalA a ∈ Ioo (0 : ℝ) 2 := by
  have hp := (coarseTerminalControls_subset ha).1
  exact ⟨div_pos (arcsin_pos.mpr hp) hp,
    (div_lt_iff₀ hp).mpr (by linarith only [ha.1, (terminal_arcsin_mem ha).2])⟩

theorem terminal_cos_gap (ha : a ∈ coarseTerminalControls) : 0 < cos a - d a := by
  obtain ⟨hl, hu⟩ := terminal_arcsin_mem ha
  rw [sub_pos, d, ← cos_arcsin]
  exact cos_lt_cos_of_nonneg_of_le_pi (coarseTerminalControls_subset ha).1.le
    (by linarith only [hu, pi_gt_three]) hl

theorem terminal_cos_lower (hθ : θ ∈ terminalPhases) : 0.92 ≤ cos θ :=
  le_trans (by norm_num) (one_sub_sq_div_two_le_cos.trans (terminal_phase_bounds hθ).1)

theorem terminalB_mem (hθ : θ ∈ terminalPhases) (ha : a ∈ coarseTerminalControls) :
    terminalB θ a ∈ Ioo (0 : ℝ) 1 := by
  have hb := mul_le_mul ha.1 (terminal_cos_lower hθ) (by norm_num)
    (coarseTerminalControls_subset ha).1.le
  have hp : 0 < a * cos θ := lt_of_lt_of_le (by norm_num) hb
  exact ⟨div_pos (terminal_cos_gap ha) hp, (div_lt_iff₀ hp).mpr
    (by linarith only [hb, cos_le_one a, (terminal_d_mem ha).1])⟩

theorem terminal_rail_lengths (hh : 0 < h) (ha : a ∈ coarseTerminalControls) :
    0 < h / a * (arcsin a - a) ∧ 0 < h / a * (arcsin a + a) ∧
    h / a * (arcsin a - a) - h / a * (arcsin a + a) = -2 * h := by
  have hp := (coarseTerminalControls_subset ha).1
  have hr := div_pos hh hp
  refine ⟨mul_pos hr (sub_pos.mpr (terminal_arcsin_mem ha).1),
    mul_pos hr (add_pos (arcsin_pos.mpr hp) hp), ?_⟩
  field_simp [hp.ne']
  ring

theorem terminal_cap_bounds (hh : 0 < h) (hθ : θ ∈ terminalPhases)
    (ha : a ∈ coarseTerminalControls) :
    h * terminalA a ∈ Ioo (0 : ℝ) (2 * h) ∧ h * terminalB θ a ∈ Ioo (0 : ℝ) h := by
  obtain ⟨hA, hA'⟩ := terminalA_mem ha
  obtain ⟨hB, hB'⟩ := terminalB_mem hθ ha
  exact ⟨⟨mul_pos hh hA, (mul_lt_mul_of_pos_left hA' hh).trans_eq (mul_comm _ _)⟩,
    ⟨mul_pos hh hB, (mul_lt_mul_of_pos_left hB' hh).trans_eq (mul_one _)⟩⟩

theorem terminal_contact_x (M y Y θ : ℝ) {e : ℝ} (he : |e| = 1) (hh : 0 < h) :
    M - (y - Y) * tan (e * θ) = M - h * ((y - Y) / (e * h)) * tan θ := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl <;>
    simp only [one_mul, neg_mul, tan_neg] <;> field_simp [hh.ne']

theorem terminalJ_add (hc : cos θ ≠ 0) (ha : a ≠ 0) :
    terminalJ θ a + terminalT θ a * tan θ = terminalB θ a := by
  rw [terminalJ, terminalW, terminalT, terminalB, tan_eq_sin_div_cos, cos_add, sin_add]
  field_simp
  linear_combination (cos a - d a) * sin_sq_add_cos_sq θ

theorem terminalJ_eq (hθ : θ ∈ terminalPhases) (ha : a ∈ coarseTerminalControls)
    (hz : terminalT θ a = z) : terminalJ θ a = terminalB θ a - z * tan θ := by
  rw [eq_sub_iff_add_eq, ← hz]
  exact terminalJ_add (by linarith only [terminal_cos_lower hθ])
    (coarseTerminalControls_subset ha).1.ne'

theorem terminal_endpoint_x (M h : ℝ) (hθ : θ ∈ terminalPhases)
    (ha : a ∈ coarseTerminalControls) (hz : terminalT θ a = z) :
    M - h / a * d a * cos θ + h / a * cos (θ + a) = M + h * terminalJ θ a ∧
    M + h * terminalJ θ a = M - h * z * tan θ + h * terminalB θ a := by
  constructor
  · rw [terminalJ, terminalW]
    ring
  · rw [terminalJ_eq hθ ha hz]
    ring

theorem hasDerivAt_terminalA (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt terminalA ((a / d a - arcsin a) / a ^ 2) a := by
  have hs : HasDerivAt arcsin (1 / d a) a :=
    hasDerivAt_arcsin (neg_one_lt_zero.trans ha.1).ne' ha.2.ne
  refine (hs.fun_div (hasDerivAt_id' a) ha.1.ne').congr_deriv ?_
  ring

theorem hasDerivAt_terminalW (θ : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (terminalW θ) (-sin (θ + a) + a / d a * cos θ) a := by
  refine (((hasDerivAt_id' a).const_add θ).cos.fun_sub
    ((hasDerivAt_d ha).mul_const (cos θ))).congr_deriv ?_
  ring

theorem hasDerivAt_terminalJ (θ : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (terminalJ θ) (deriv (terminalW θ) a / a - terminalW θ a / a ^ 2) a := by
  have hw := (hasDerivAt_terminalW θ ha).differentiableAt.hasDerivAt
  refine (hw.fun_div (hasDerivAt_id' a) ha.1.ne').congr_deriv ?_
  field_simp [ha.1.ne']

theorem hasDerivAt_terminalK (U θ : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (terminalK U θ) (deriv terminalA a - U * deriv (terminalJ θ) a) a :=
  (hasDerivAt_terminalA ha).differentiableAt.hasDerivAt.fun_sub
    ((hasDerivAt_terminalJ θ ha).differentiableAt.hasDerivAt.const_mul U)

theorem abs_terminalW_le (θ : ℝ) (ha : a ∈ coarseTerminalControls) :
    |terminalW θ a| ≤ 2 := by
  have hd : |d a| ≤ 1 := by
    rw [abs_of_pos (d_pos (coarseTerminalControls_subset ha))]
    exact (terminal_d_mem ha).2.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (abs_cos_le_one _) (mul_le_mul hd (abs_cos_le_one θ)
    (abs_nonneg _) zero_le_one)).trans_eq (by norm_num)

theorem abs_deriv_terminalW_le (θ : ℝ) (ha : a ∈ coarseTerminalControls) :
    |deriv (terminalW θ) a| ≤ 1 + a / d a := by
  have hu := coarseTerminalControls_subset ha
  have hp := div_pos hu.1 (d_pos hu)
  rw [(hasDerivAt_terminalW θ hu).deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_pos hp]
  exact add_le_add (abs_sin_le_one _) (mul_le_of_le_one_right hp.le (abs_cos_le_one θ))

private theorem terminal_ratio_lt (ha : a ∈ coarseTerminalControls) :
    a / d a < 29 / 40 * (3 / 2) :=
  (div_lt_div₀' ha.2 (terminal_d_mem ha).1 (by norm_num) (by norm_num)).trans_eq (by norm_num)

theorem abs_deriv_terminalA_lt (ha : a ∈ coarseTerminalControls) :
    |deriv terminalA a| < 1235 / 196 := by
  have hu := coarseTerminalControls_subset ha
  rw [(hasDerivAt_terminalA hu).deriv, abs_div, abs_of_pos (pow_pos hu.1 2)]
  calc
    _ < ((29 : ℝ) / 40 * (3 / 2) + 2) / (7 / 10) ^ 2 := by
      refine div_lt_div₀ ?_ (pow_le_pow_left₀ (by norm_num) ha.1 2) (by norm_num) (by norm_num)
      refine (abs_sub _ _).trans_lt ?_
      rw [abs_of_pos (div_pos hu.1 (d_pos hu)), abs_of_pos (arcsin_pos.mpr hu.1)]
      exact add_lt_add (terminal_ratio_lt ha) ((terminal_arcsin_mem ha).2.trans (by norm_num))
    _ = _ := by norm_num

theorem abs_deriv_terminalJ_lt (θ : ℝ) (ha : a ∈ coarseTerminalControls) :
    |deriv (terminalJ θ) a| < 2769 / 392 := by
  have hu := coarseTerminalControls_subset ha
  have hw := (abs_deriv_terminalW_le θ ha).trans_lt (add_lt_add_right (terminal_ratio_lt ha) 1)
  rw [(hasDerivAt_terminalJ θ hu).deriv]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_div, abs_div, abs_of_pos hu.1, abs_of_pos (pow_pos hu.1 2)]
  calc
    _ < (1 + 29 / 40 * (3 / 2)) / (7 / 10) + 2 / (7 / 10) ^ 2 :=
      add_lt_add_of_lt_of_le (div_lt_div₀ hw ha.1 (by norm_num) (by norm_num))
        (div_le_div₀ (by norm_num) (abs_terminalW_le θ ha) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) ha.1 2))
    _ = _ := by norm_num

theorem abs_deriv_terminalK_lt (hU : |U| ≤ 8 / 5) (θ : ℝ) (ha : a ∈ coarseTerminalControls) :
    |deriv (terminalK U θ) a| < 20 := by
  rw [(hasDerivAt_terminalK U θ (coarseTerminalControls_subset ha)).deriv]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  have hA : |deriv terminalA a| < 7 := (abs_deriv_terminalA_lt ha).trans (by norm_num)
  have hJ : |deriv (terminalJ θ) a| < 8 := (abs_deriv_terminalJ_lt θ ha).trans (by norm_num)
  exact (add_lt_add_of_lt_of_le hA
    (mul_le_mul hU hJ.le (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem abs_terminalK_sub_le (hU : |U| ≤ 8 / 5) (θ : ℝ) (ha : a ∈ coarseTerminalControls)
    (hb : b ∈ coarseTerminalControls) :
    |terminalK U θ a - terminalK U θ b| ≤ 20 * |a - b| := by
  have hd (x : ℝ) (hx : x ∈ coarseTerminalControls) : DifferentiableAt ℝ (terminalK U θ) x :=
    (hasDerivAt_terminalK U θ (coarseTerminalControls_subset hx)).differentiableAt
  have hm (x : ℝ) (hx : x ∈ coarseTerminalControls) : ‖deriv (terminalK U θ) x‖ ≤ 20 := by
    rw [Real.norm_eq_abs]
    exact (abs_deriv_terminalK_lt hU θ hx).le
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hd hm hb ha

end Calibration

open Calibration

namespace ODERootData

variable (R : ODERootData)

theorem terminal_mean_eq (h a : ℝ) :
    (h / a * (R.terminalShortArc a).span + h / a * (R.terminalLongArc a).span) / 2 =
      h * terminalA a := by
  rw [R.terminal_mean, terminalA, mul_div_assoc]

theorem abs_U_star_le : |R.U_star| ≤ 8 / 5 := by
  rw [abs_of_pos R.U_star_pos]
  exact R.U_bracket.2.le.trans (by norm_num)

def referenceTerminalResidual : ℝ :=
  terminalK R.U_star R.q R.referenceTerminalControl - R.f R.q

end ODERootData

namespace LowerNumericCertificate

variable {R : ODERootData} (C : LowerNumericCertificate R) {z Y Y' : ℝ} {n : ℕ}
include C

theorem restart_terminal_cost_error (he : |z - R.queryHeight R.q| ≤ 3 / 1250000000) :
    |terminalK R.U_star R.q (terminalControl R.q z) -
      terminalK R.U_star R.q R.referenceTerminalControl| ≤ 3 / 11875000 := by
  have ha := (C.restart_terminal (he.trans (by norm_num))).1
  calc
    _ ≤ 20 * |terminalControl R.q z - R.referenceTerminalControl| :=
      abs_terminalK_sub_le R.abs_U_star_le R.q (Ioo_subset_Icc_self ha)
        (Ioo_subset_Icc_self C.reference_terminal.1)
    _ ≤ 20 * (3 / 237500000) :=
      mul_le_mul_of_nonneg_left (C.restart_terminal_control_error he) (by norm_num)
    _ = _ := by norm_num

theorem frozen_terminal_endpoint_x (M : ℝ)
    (href : R.y₀ - Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q)
    (hY : |Y' - Y| ≤ freezeBudget n (R.cycleWidth n)) :
    let a := R.frozenTerminalControl n Y'
    M + R.cycleWidth n * terminalJ R.q a =
      M - (R.y₀ - Y') * tan ((-1) ^ n * R.q) + R.cycleWidth n * terminalB R.q a := by
  have he := (R.frozenTerminalHeight_error href hY).2
  have hq := (C.restart_terminal_box (he.trans (by norm_num))).1
  obtain ⟨ha, ht, _⟩ := C.frozen_terminal href hY
  dsimp only
  rw [terminal_contact_x M R.y₀ Y' R.q (abs_neg_one_pow n) (R.cycleWidth_pos n)]
  exact (terminal_endpoint_x M _ hq (Ioo_subset_Icc_self ha) ht).2

theorem frozen_terminal_cost_error
    (href : R.y₀ - Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q)
    (hY : |Y' - Y| ≤ freezeBudget n (R.cycleWidth n)) :
    |terminalK R.U_star R.q (R.frozenTerminalControl n Y') -
      terminalK R.U_star R.q R.referenceTerminalControl| ≤ 3 / 11875000 :=
  C.restart_terminal_cost_error (R.frozenTerminalHeight_error href hY).2

end LowerNumericCertificate
end DelaunayStretch
