module

public import DelaunayDirect.NumericInterface.UpperContactCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {z : ℝ}

def L_star : ℝ := R.s + R.t_star

theorem L_star_eq : R.L_star = R.A_0 - R.E_0 := by
  unfold L_star
  linarith [R.C_star_eq, show R.C_star = R.A_0 - R.s from rfl]

theorem neg_q_sub_L_star : -R.q - R.L_star = R.p := by
  unfold q ODE.q L_star
  ring

theorem L_star_bounds : 0 < R.L_star ∧ R.L_star < 0.684 ∧ 0.684 < -2 * R.q := by
  have hb := R.box
  simp only [ODE.InRootBox, abs_le] at hb
  unfold L_star q ODE.q
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem cos_A_0_gt : 0.75 < cos R.A_0 := by
  rw [R.cos_A_0, ← sq_lt_sq₀ (by norm_num) (ODE.c_pos R.controls_abs.1).le,
    ODE.c_sq R.controls_abs.1]
  have hs : R.s ^ 2 < (0.654 : ℝ) ^ 2 := sq_lt_sq' (by linarith [abs_le.mp R.box.2.2.2.1])
    (by linarith [abs_le.mp R.box.2.2.2.1])
  linarith

theorem cos_E_0_gt : 0.99 < cos R.E_0 := by
  rw [R.cos_E_0, ← sq_lt_sq₀ (by norm_num) (ODE.c_pos R.controls_abs.2).le,
    ODE.c_sq R.controls_abs.2]
  have ht : R.t_star ^ 2 < (0.03 : ℝ) ^ 2 := sq_lt_sq' (by linarith [abs_le.mp R.box.2.2.2.2])
    (by linarith [abs_le.mp R.box.2.2.2.2])
  linarith

theorem tan_half_A_0_lt : tan (R.A_0 / 2) < 3 / 8 := by
  have hc : 0 < cos (R.A_0 / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [R.A_0_mem.1, pi_pos], by linarith [R.A_0_mem.2, pi_pos]⟩
  have he : tan (R.A_0 / 2) * (1 + cos R.A_0) = R.s := by
    have hc₂ := cos_two_mul (R.A_0 / 2)
    have hs₂ := sin_two_mul (R.A_0 / 2)
    rw [show 2 * (R.A_0 / 2) = R.A_0 by ring] at hc₂ hs₂
    rw [← R.sin_A_0, hc₂, hs₂]
    linear_combination 2 * cos (R.A_0 / 2) * tan_mul_cos hc.ne'
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1 + cos R.A_0 by linarith [R.cos_A_0_gt])
  rw [he]
  linarith [R.cos_A_0_gt, abs_le.mp R.box.2.2.2.1]

theorem sin_D_bounds : sin R.D ∈ Ioo 0.673 0.674 := by
  have h := sin_sq_add_cos_sq R.D
  rw [R.cos_D] at h
  have hs := sin_pos_of_pos_of_lt_pi R.D_mem.1 (by linarith [R.D_mem.2, two_le_pi])
  have hlo : (0.739 : ℝ) ^ 2 < R.D ^ 2 :=
    pow_lt_pow_left₀ (by linarith [R.D_bracket.1]) (by norm_num) (by decide)
  have hhi : R.D ^ 2 < (0.7391 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by linarith [R.D_bracket.2]) R.D_mem.1.le (by decide)
  rw [mem_Ioo, ← sq_lt_sq₀ (by norm_num) hs.le, ← sq_lt_sq₀ hs.le (by norm_num)]
  constructor <;> linarith

theorem tan_D_lt_one : tan R.D < 1 := by
  rw [tan_eq_sin_div_cos, R.cos_D, div_lt_iff₀ R.D_mem.1]
  linarith [R.sin_D_bounds.2, R.D_bracket.1]

theorem one_lt_price_cos_D : 1 < R.U_star * cos R.D := by
  simpa only [cos_neg] using R.one_lt_price_cos (z := -R.D) ⟨le_rfl, R.p_mem.1⟩

theorem j_initial_gt : 0.14 < R.j (-R.D) := by
  rw [R.j_initial]
  have h : 1.593 * 0.673 ≤ R.U_star * sin R.D :=
    mul_le_mul (by linarith [R.price_bracket.1]) R.sin_D_bounds.1.le (by norm_num) R.price_pos.le
  linarith

def alpha (z : ℝ) : ℝ := R.g z / R.gSlope z

theorem alpha_initial : R.alpha (-R.D) = 0 := by rw [alpha, R.g_initial, zero_div]

end ODERootData

namespace UpperTraceCert

open ODERootData

variable {R : ODERootData} (T : UpperTraceCert R) {z : ℝ}
include T

theorem g_q_pos : 0 < R.g R.q := by
  rw [← R.g_initial]
  exact T.strictMonoOn_g ⟨le_rfl, R.p_mem.1⟩ R.q_mem R.phase_order.1

theorem gSecond_pos (hz : z ∈ Icc (-R.D) R.p) : 0 < R.gSecond z := by
  have hz₀ := hz.2.trans_lt R.phase_order.2.2.2
  have hs := sin_neg_of_neg_of_neg_pi_lt hz₀ (by linarith [hz.1, R.D_mem.2, two_le_pi])
  have ht := tan_neg_of_neg_of_pi_div_two_lt hz₀ (by linarith [hz.1, R.D_mem.2, two_le_pi])
  unfold gSecond
  linarith only [T.projection_bound z hz, mul_neg_of_pos_of_neg (T.slope_bounds hz).1 ht,
    mul_neg_of_pos_of_neg R.price_pos hs]

theorem hasDerivAt_alpha (hz : z ∈ Icc (-R.D) R.p) :
    HasDerivAt R.alpha (1 - R.g z * R.gSecond z / R.gSlope z ^ 2) z := by
  have hg := (T.gSlope_pos hz).ne'
  refine ((R.hasDerivAt_g hz).fun_div (R.hasDerivAt_gSlope hz) hg).congr_deriv ?_
  rw [gSecond, sub_div, ← sq, div_self (pow_ne_zero 2 hg)]

theorem continuousOn_alpha : ContinuousOn R.alpha (Icc (-R.D) R.p) :=
  fun _ hz => (T.hasDerivAt_alpha hz).continuousAt.continuousWithinAt

theorem deriv_alpha_le_one (hz : z ∈ Icc (-R.D) R.p) : deriv R.alpha z ≤ 1 := by
  rw [(T.hasDerivAt_alpha hz).deriv]
  exact sub_le_self _ (div_nonneg (mul_nonneg (T.g_nonneg hz) (T.gSecond_pos hz).le)
    (sq_nonneg _))

end UpperTraceCert

structure UpperSectorTraceCert (R : ODERootData) : Prop where
  gSecond_lt : ∀ z ∈ Icc (-R.D) R.p, R.gSecond z < 2 * R.gSlope z
  jSecond_gt : ∀ z ∈ Icc (-R.D) R.p, 2 * (-R.jSlope z) < R.jSecond z
  alpha_lower : ∀ z ∈ Icc (-R.D) R.p, 0.8 < 1 - R.g z * R.gSecond z / R.gSlope z ^ 2

namespace UpperSectorTraceCert

variable {R : ODERootData} (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {z : ℝ}
include H T

theorem deriv_alpha_bounds (hz : z ∈ Icc (-R.D) R.p) : deriv R.alpha z ∈ Ioo 0.8 1.1 := by
  refine ⟨?_, (T.deriv_alpha_le_one hz).trans_lt (by norm_num)⟩
  rw [(T.hasDerivAt_alpha hz).deriv]
  exact H.alpha_lower z hz

theorem strictMonoOn_alpha : StrictMonoOn R.alpha (Icc (-R.D) R.p) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) T.continuousOn_alpha
    (fun _ hz => lt_trans (by norm_num) (H.deriv_alpha_bounds T (interior_subset hz)).1)

theorem alpha_range : R.alpha '' Icc (-R.D) R.q = Icc 0 (R.alpha R.q) := by
  have h := Icc_subset_Icc (le_refl (-R.D)) R.q_mem.2
  rw [(T.continuousOn_alpha.mono h).image_Icc_of_monotoneOn R.q_mem.1
    ((H.strictMonoOn_alpha T).monotoneOn.mono h), R.alpha_initial]

end UpperSectorTraceCert

end DelaunayDirect
