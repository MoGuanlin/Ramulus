module

public import DelaunayStretch.NumericInterface.RailQuery
import DelaunayStretch.NumericInterface.RailPrefixBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set

namespace Calibration

def terminalPhases : Set ℝ := Icc (-2 / 5) (-199 / 500)
def terminalHeights : Set ℝ := Icc (407 / 500) (817 / 1000)

def coarseTerminalControls : Set ℝ := Icc (7 / 10) (29 / 40)

variable {θ a b z w : ℝ}

theorem coarseTerminalControls_subset : coarseTerminalControls ⊆ Ioo (0 : ℝ) 1 := by
  intro a ha
  exact ⟨lt_of_lt_of_le (by norm_num) ha.1, lt_of_le_of_lt ha.2 (by norm_num)⟩

def terminalA₁ (a : ℝ) : ℝ := sin a - a * cos a
def terminalB₁ (a : ℝ) : ℝ := 1 / d a - cos a - a * sin a
theorem terminalB₁_zero : terminalB₁ 0 = 0 := by simp [terminalB₁, d]

theorem hasDerivAt_terminalA₁ (a : ℝ) : HasDerivAt terminalA₁ (a * sin a) a := by
  refine ((hasDerivAt_sin a).fun_sub ((hasDerivAt_id' a).fun_mul
    (hasDerivAt_cos a))).congr_deriv ?_
  ring

theorem hasDerivAt_terminalB₁ (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt terminalB₁ (a * (1 / d a ^ 3 - cos a)) a := by
  have hi := (hasDerivAt_const a (1 : ℝ)).fun_div (hasDerivAt_d ha) (d_pos ha).ne'
  refine ((hi.fun_sub (hasDerivAt_cos a)).fun_sub
    ((hasDerivAt_id' a).fun_mul (hasDerivAt_sin a))).congr_deriv ?_
  field_simp [(d_pos ha).ne']
  ring

theorem strictMonoOn_terminalA₁ : StrictMonoOn terminalA₁ (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun x _ => (hasDerivAt_terminalA₁ x).continuousAt.continuousWithinAt) ?_
  rw [interior_Ico]
  intro x hx
  rw [(hasDerivAt_terminalA₁ x).deriv]
  exact mul_pos hx.1 (sin_pos_of_pos_of_lt_pi hx.1 (by linarith only [hx.2, pi_gt_three]))

theorem strictMonoOn_terminalB₁ : StrictMonoOn terminalB₁ (Ico (0 : ℝ) 1) := by
  have hi : ContinuousOn (fun x => 1 / d x) (Ico (0 : ℝ) 1) := by
    refine continuousOn_const.div (by unfold d; fun_prop) fun x hx => ?_
    exact (sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hx.1 hx.2 (by decide : 2 ≠ 0)))).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    ((hi.sub continuous_cos.continuousOn).sub (by fun_prop)) ?_
  rw [interior_Ico]
  intro x hx
  have hd : d x < 1 := (sqrt_lt' zero_lt_one).mpr (by nlinarith only [hx.1])
  have hp := d_pos hx
  rw [(hasDerivAt_terminalB₁ hx).deriv]
  exact mul_pos hx.1 (sub_pos.mpr ((cos_le_one x).trans_lt
    (one_lt_one_div (pow_pos hp _) (pow_lt_one₀ hp.le hd (by decide)))))

theorem terminalA₁_pos (ha : a ∈ Ioo (0 : ℝ) 1) : 0 < terminalA₁ a :=
  sub_pos.mpr (mul_cos_lt_sin ⟨ha.1, by linarith only [ha.2, pi_gt_three]⟩)

theorem terminalB₁_pos (ha : a ∈ Ioo (0 : ℝ) 1) : 0 < terminalB₁ a := by
  rw [← terminalB₁_zero]
  exact strictMonoOn_terminalB₁ (by norm_num) (Ioo_subset_Ico_self ha) ha.1

theorem hasDerivAt_terminalT (θ : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (terminalT θ)
      ((-cos θ * terminalA₁ a + sin θ * terminalB₁ a) / a ^ 2) a := by
  have hn := ((hasDerivAt_id' a).const_add θ).sin.fun_sub ((hasDerivAt_d ha).mul_const (sin θ))
  refine (hn.fun_div (hasDerivAt_id' a) ha.1.ne').congr_deriv ?_
  simp only [cos_add, sin_add, terminalA₁, terminalB₁]
  field_simp [(d_pos ha).ne', ha.1.ne']
  linear_combination sin θ * d_sq ha

theorem differentiableOn_terminalT (θ : ℝ) : DifferentiableOn ℝ (terminalT θ) (Ioo 0 1) :=
  fun _ ha => (hasDerivAt_terminalT θ ha).differentiableAt.differentiableWithinAt

theorem terminal_phase_bounds (hθ : θ ∈ terminalPhases) :
    cos (2 / 5) ≤ cos θ ∧ sin θ < 0 := by
  obtain ⟨hl, hu⟩ := hθ
  constructor
  · rw [← cos_neg θ]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three]) (by linarith)
  · exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_gt_three])

theorem deriv_terminalT_neg (hθ : θ ∈ terminalPhases) (ha : a ∈ Ioo (0 : ℝ) 1) :
    deriv (terminalT θ) a < 0 := by
  obtain ⟨hc, hs⟩ := terminal_phase_bounds hθ
  have hp : 0 < cos (2 / 5) := lt_of_lt_of_le (by norm_num) one_sub_sq_div_two_le_cos
  rw [(hasDerivAt_terminalT θ ha).deriv]
  exact div_neg_of_neg_of_pos (add_neg
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (hp.trans_le hc)) (terminalA₁_pos ha))
    (mul_neg_of_neg_of_pos hs (terminalB₁_pos ha))) (pow_pos ha.1 _)

theorem strictAntiOn_terminalT (hθ : θ ∈ terminalPhases) :
    StrictAntiOn (terminalT θ) (Ioo 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioo _ _) (differentiableOn_terminalT θ).continuousOn
    fun _ ha => deriv_terminalT_neg hθ (interior_subset ha)

private theorem terminalT_eq_add (θ a : ℝ) :
    terminalT θ a = (sin (θ + a) + d a * sin (-θ)) / a := by
  rw [terminalT, sin_neg, mul_neg, sub_eq_add_neg]

theorem terminalT_left (hθ : θ ∈ terminalPhases) :
    0.817 + 0.0005 < terminalT θ (7 / 10) := by
  obtain ⟨hl, hu⟩ := hθ
  have hs : sinLower7 0.3 ≤ sin (θ + 7 / 10) := by
    refine (sinLower7_lt_sin (by norm_num)).le.trans ?_
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_gt_three]) (by linarith)
  have ht : sinLower7 0.398 ≤ sin (-θ) := by
    refine (sinLower7_lt_sin (by norm_num)).le.trans ?_
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_gt_three]) (by linarith)
  have hd : 0.7141 < d (7 / 10) := lt_sqrt_of_sq_lt (by norm_num)
  rw [terminalT_eq_add, lt_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 10)]
  exact lt_of_lt_of_le (by norm_num [sinLower7]) (add_le_add hs
    (mul_le_mul hd.le ht (by norm_num [sinLower7]) (by linarith only [hd])))

theorem terminalT_right (hθ : θ ∈ terminalPhases) :
    terminalT θ (29 / 40) < 0.814 - 0.0005 := by
  obtain ⟨hl, hu⟩ := hθ
  have hs : sin (θ + 29 / 40) ≤ sin 0.327 :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_gt_three]) (by linarith)
  have ht : sin (-θ) ≤ sin 0.4 :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_gt_three]) (by linarith)
  have hd : d (29 / 40) < 0.68875 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 ≤ sin (-θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
  rw [terminalT_eq_add, div_lt_iff₀ (by norm_num : (0 : ℝ) < 29 / 40)]
  refine (add_le_add hs (mul_le_mul hd.le ht hp (by norm_num))).trans_lt ?_
  linarith only [sin_lt_sub_cube_add_pow_five (show (0 : ℝ) < 0.327 by norm_num),
    sin_lt_sub_cube_add_pow_five (show (0 : ℝ) < 0.4 by norm_num)]

theorem terminal_slope_guard :
    19 / 100 < cos (2 / 5) * terminalA₁ (7 / 10) / (29 / 40) ^ 2 := by
  have hc : 0.92 ≤ cos (2 / 5) := le_trans (by norm_num) one_sub_sq_div_two_le_cos
  have ha : 0.1086 ≤ terminalA₁ (7 / 10) := by
    have hs := sinLower7_lt_sin (show (0 : ℝ) < 7 / 10 by norm_num)
    unfold sinLower7 at hs
    unfold terminalA₁
    linarith only [hs, cos_le_one_sub_sq_div_two_add_pow_four (7 / 10)]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < (29 / 40) ^ 2)]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul hc ha (by norm_num) (by linarith only [hc]))

theorem neg_deriv_terminalT_ge (hθ : θ ∈ terminalPhases) (ha : a ∈ coarseTerminalControls) :
    cos (2 / 5) * terminalA₁ (7 / 10) / (29 / 40) ^ 2 ≤ -deriv (terminalT θ) a := by
  have hu := coarseTerminalControls_subset ha
  obtain ⟨hc, hs⟩ := terminal_phase_bounds hθ
  have hp : 0 < cos θ := lt_of_lt_of_le (by norm_num) (one_sub_sq_div_two_le_cos.trans hc)
  have hA := strictMonoOn_terminalA₁.monotoneOn (by norm_num) (Ioo_subset_Ico_self hu) ha.1
  have hB := mul_neg_of_neg_of_pos hs (terminalB₁_pos hu)
  rw [(hasDerivAt_terminalT θ hu).deriv, ← neg_div, neg_add, neg_mul, neg_neg]
  apply div_le_div₀ (add_nonneg (mul_pos hp (terminalA₁_pos hu)).le (neg_nonneg.mpr hB.le))
    _ (pow_pos hu.1 _) (pow_le_pow_left₀ hu.1.le ha.2 2)
  exact le_add_of_le_of_nonneg (mul_le_mul hc hA (terminalA₁_pos (by norm_num)).le hp.le)
    (neg_nonneg.mpr hB.le)

theorem neg_deriv_terminalT_gt (hθ : θ ∈ terminalPhases) (ha : a ∈ coarseTerminalControls) :
    19 / 100 < -deriv (terminalT θ) a :=
  terminal_slope_guard.trans_le (neg_deriv_terminalT_ge hθ ha)

def terminalControl (θ : ℝ) : ℝ → ℝ :=
  Function.invFunOn (terminalT θ) (Ioo (7 / 10) (29 / 40))

private theorem terminalHeight_mem_image (hθ : θ ∈ terminalPhases) (hz : z ∈ terminalHeights) :
    z ∈ terminalT θ '' Ioo (7 / 10) (29 / 40) := by
  have hc := (differentiableOn_terminalT θ).continuousOn.mono coarseTerminalControls_subset
  apply intermediate_value_Ioo' (by norm_num) hc
  exact ⟨(terminalT_right hθ).trans_le (le_trans (by norm_num) hz.1),
    hz.2.trans_lt (lt_trans (by norm_num) (terminalT_left hθ))⟩

theorem terminalControl_mem (hθ : θ ∈ terminalPhases) (hz : z ∈ terminalHeights) :
    terminalControl θ z ∈ Ioo (7 / 10) (29 / 40) :=
  Function.invFunOn_mem (terminalHeight_mem_image hθ hz)

theorem terminalT_terminalControl (hθ : θ ∈ terminalPhases) (hz : z ∈ terminalHeights) :
    terminalT θ (terminalControl θ z) = z :=
  Function.invFunOn_eq (terminalHeight_mem_image hθ hz)

theorem terminalControl_mem_unit (hθ : θ ∈ terminalPhases) (hz : z ∈ terminalHeights) :
    terminalControl θ z ∈ Ioo (0 : ℝ) 1 :=
  coarseTerminalControls_subset (Ioo_subset_Icc_self (terminalControl_mem hθ hz))

theorem terminalControl_eq_iff (hθ : θ ∈ terminalPhases) (hz : z ∈ terminalHeights)
    (ha : a ∈ Ioo (0 : ℝ) 1) : terminalControl θ z = a ↔ terminalT θ a = z := by
  rw [← (strictAntiOn_terminalT hθ).injOn.eq_iff (terminalControl_mem_unit hθ hz) ha,
    terminalT_terminalControl hθ hz, eq_comm]

theorem terminalControl_mem_iff (hθ : θ ∈ terminalPhases) (hz : z ∈ terminalHeights)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    terminalControl θ z ∈ Ioo a b ↔ z < terminalT θ a ∧ terminalT θ b < z := by
  have hu := terminalControl_mem_unit hθ hz
  rw [mem_Ioo, ← (strictAntiOn_terminalT hθ).lt_iff_gt hu ha,
    ← (strictAntiOn_terminalT hθ).lt_iff_gt hb hu, terminalT_terminalControl hθ hz]

theorem abs_sub_le_terminalT (hθ : θ ∈ terminalPhases) (ha : a ∈ coarseTerminalControls)
    (hb : b ∈ coarseTerminalControls) :
    |a - b| ≤ 100 / 19 * |terminalT θ a - terminalT θ b| := by
  have hd := (differentiableOn_terminalT θ).mono coarseTerminalControls_subset
  have step {x y : ℝ} (hx : x ∈ coarseTerminalControls) (hy : y ∈ coarseTerminalControls)
      (hxy : x ≤ y) : |x - y| ≤ 100 / 19 * |terminalT θ x - terminalT θ y| := by
    have h := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hd.continuousOn
      (hd.mono interior_subset) (C := -(19 / 100))
      (fun _ hu => by linarith only [neg_deriv_terminalT_gt hθ (interior_subset hu)])
      x hx y hy hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith only [h, le_abs_self (terminalT θ x - terminalT θ y)]
  rcases le_total a b with hab | hba
  · exact step ha hb hab
  · rw [abs_sub_comm, abs_sub_comm (terminalT θ a)]
    exact step hb ha hba

theorem terminalControl_error (hθ : θ ∈ terminalPhases) (hz : z ∈ terminalHeights)
    (hw : w ∈ terminalHeights) :
    |terminalControl θ z - terminalControl θ w| ≤ 100 / 19 * |z - w| := by
  have h := abs_sub_le_terminalT hθ (Ioo_subset_Icc_self (terminalControl_mem hθ hz))
    (Ioo_subset_Icc_self (terminalControl_mem hθ hw))
  rwa [terminalT_terminalControl hθ hz, terminalT_terminalControl hθ hw] at h

theorem terminal_height_error {n : ℕ} {e h y Y Y' : ℝ} (he : |e| = 1) (hh : 0 < h)
    (href : y - Y = e * h * z) (hY : |Y' - Y| ≤ freezeBudget n h) :
    let w := (y - Y') / (e * h)
    w - z = -(Y' - Y) / (e * h) ∧ |w - z| ≤ 3 / 1250000000 := by
  have hp : |e * h| = h := by rw [abs_mul, he, one_mul, abs_of_pos hh]
  have hn : e * h ≠ 0 := abs_pos.mp (hh.trans_eq hp.symm)
  intro w
  have hw : w - z = -(Y' - Y) / (e * h) := by
    dsimp only [w]
    rw [div_sub' hn, ← href]
    ring
  refine ⟨hw, ?_⟩
  rw [hw, abs_div, abs_neg, hp, div_le_iff₀ hh]
  rw [freezeBudget_eq] at hY
  linarith only [hY]

end Calibration

open Calibration

namespace ODERootData

variable (R : ODERootData) {n : ℕ} {Y Y' : ℝ}

def referenceTerminalControl : ℝ := terminalControl R.q (R.queryHeight R.q)

def frozenTerminalHeight (n : ℕ) (Y' : ℝ) : ℝ :=
  (R.y₀ - Y') / ((-1) ^ n * R.cycleWidth n)

def frozenTerminalControl (n : ℕ) (Y' : ℝ) : ℝ :=
  terminalControl R.q (R.frozenTerminalHeight n Y')

theorem frozenTerminalHeight_error
    (href : R.y₀ - Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q)
    (hY : |Y' - Y| ≤ freezeBudget n (R.cycleWidth n)) :
    R.frozenTerminalHeight n Y' - R.queryHeight R.q = -(Y' - Y) / ((-1) ^ n * R.cycleWidth n) ∧
      |R.frozenTerminalHeight n Y' - R.queryHeight R.q| ≤ 3 / 1250000000 :=
  terminal_height_error (abs_neg_one_pow n) (R.cycleWidth_pos n) href hY

end ODERootData

namespace LowerNumericCertificate

variable {R : ODERootData} (C : LowerNumericCertificate R) {z Y Y' : ℝ} {n : ℕ}
include C

theorem restart_terminal_box (he : |z - R.queryHeight R.q| ≤ 0.0001) :
    R.q ∈ terminalPhases ∧ z ∈ terminalHeights := by
  obtain ⟨hq, hz⟩ := C.restart_box he
  exact ⟨Ioo_subset_Icc_self hq, Ioo_subset_Icc_self hz⟩

theorem restart_terminal (he : |z - R.queryHeight R.q| ≤ 0.0001) :
    terminalControl R.q z ∈ Ioo (7 / 10) (29 / 40) ∧ terminalT R.q (terminalControl R.q z) = z := by
  obtain ⟨hq, hz⟩ := C.restart_terminal_box he
  exact ⟨terminalControl_mem hq hz, terminalT_terminalControl hq hz⟩

theorem reference_terminal :
    R.referenceTerminalControl ∈ Ioo (7 / 10) (29 / 40) ∧
      terminalT R.q R.referenceTerminalControl = R.queryHeight R.q :=
  C.restart_terminal (by norm_num)

theorem restart_terminal_control_error (he : |z - R.queryHeight R.q| ≤ 3 / 1250000000) :
    |terminalControl R.q z - R.referenceTerminalControl| ≤ 3 / 237500000 := by
  obtain ⟨hq, hz⟩ := C.restart_terminal_box (he.trans (by norm_num))
  have hw := (C.restart_terminal_box (z := R.queryHeight R.q) (by norm_num)).2
  calc
    _ ≤ 100 / 19 * |z - R.queryHeight R.q| := terminalControl_error hq hz hw
    _ ≤ 100 / 19 * (3 / 1250000000) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by norm_num

theorem frozen_terminal (href : R.y₀ - Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q)
    (hY : |Y' - Y| ≤ freezeBudget n (R.cycleWidth n)) :
    R.frozenTerminalControl n Y' ∈ Ioo (7 / 10) (29 / 40) ∧
      terminalT R.q (R.frozenTerminalControl n Y') = R.frozenTerminalHeight n Y' ∧
      |R.frozenTerminalControl n Y' - R.referenceTerminalControl| ≤ 3 / 237500000 := by
  have he := (R.frozenTerminalHeight_error href hY).2
  obtain ⟨ha, ht⟩ := C.restart_terminal (he.trans (by norm_num))
  exact ⟨ha, ht, C.restart_terminal_control_error he⟩

end LowerNumericCertificate
end DelaunayStretch
