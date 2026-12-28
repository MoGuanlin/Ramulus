module

public import DelaunayDirect.WeakPrice.Repair.ExtendedJets
public import DelaunayDirect.WeakPrice.Repair.IntegratedAllowance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set MeasureTheory
open scoped ENNReal

variable {f : Reading} {p : ℝ}

theorem Level.aedisjoint_box_reflected (l : Level) :
    AEDisjoint volume l.box (rightAnglePoint ⁻¹' l.box) := by
  rw [AEDisjoint, measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_imp_of_ae_restrict l.ae_lt_one_of_mem_box] with y hy
  intro h
  have hw : 2 - y.1 ≤ 1 := (show rightAnglePoint y ∈ l.box from h.2).1.2
  linarith only [hy h.1, hw]

theorem Input.lintegral_extendedD_eq (hf : Input f p) (l : Level) :
    (∫⁻ y in l.extendedBox, ENNReal.ofReal (extendedD f p y)) =
      2 * ∫⁻ y in l.box, ENNReal.ofReal (D (Repair.symmReading f) p y) := by
  have hm := l.measurableSet_box.preimage measurePreserving_rightAnglePoint.measurable
  rw [l.extendedBox_eq_union, Measure.restrict_union₀ l.aedisjoint_box_reflected
    hm.nullMeasurableSet, lintegral_add_measure, two_mul]
  refine congrArg₂ (· + ·) (lintegral_congr_ae ((ae_extendedD_eq f p l).fun_comp
    ENNReal.ofReal)) ?_
  exact (lintegral_congr_ae ((ae_extendedD_eq_reflected f p l).fun_comp ENNReal.ofReal)).trans
    (l.measurePreserving_rightAnglePoint_box.lintegral_comp'
      (hf.symmReading.aemeasurable_D l).ennreal_ofReal)

theorem Input.lintegral_extendedD_le (hf : Input f p) (l : Level) :
    (∫⁻ y in l.extendedBox, ENNReal.ofReal (extendedD f p y)) ≤
      ENNReal.ofReal (72 * exp (4 * (l.T + 1))) * A f p := by
  rw [hf.lintegral_extendedD_eq l]
  refine (mul_le_mul_of_nonneg_left (hf.lintegral_D_symmReading_le l) zero_le).trans_eq ?_
  rw [two_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

theorem Input.integrableOn_extendedD (hf : Input f p) (l : Level) (hA : A f p ≠ ∞) :
    IntegrableOn (extendedD f p) l.extendedBox := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (hf.aemeasurable_extendedD l).aestronglyMeasurable
    (Filter.Eventually.of_forall (extendedD_nonneg f p))).mp ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)
    (hf.lintegral_extendedD_le l)

namespace Level

theorem ε_pos (l : Level) : 0 < l.ε := by
  unfold ε
  positivity

theorem ε_le (l : Level) : l.ε ≤ ((2 : ℝ) ^ 32)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) l.large)

theorem ε_pow_eq_rpow (l : Level) (n : ℕ) :
    l.ε ^ n = (2 : ℝ) ^ (-((n : ℝ) * l.b)) := by
  rw [ε, inv_pow, ← pow_mul, Nat.mul_comm, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Nat.cast_mul, rpow_natCast]

theorem T_eq_pow (l : Level) : l.T = (2 : ℝ) ^ (3 * l.b) := by
  rw [T, ε, inv_pow, inv_inv, ← pow_mul, Nat.mul_comm]

theorem five_hundred_mul_b_lt_T (l : Level) : 500 * (l.b : ℝ) < l.T := by
  have growth : ∀ b : ℕ, 32 ≤ b → 500 * b < 2 ^ (3 * b) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ b hb ih =>
      rw [Nat.mul_succ 3, pow_add]
      norm_num
      omega
  rw [l.T_eq_pow]
  exact_mod_cast growth l.b l.large

theorem two_le_T (l : Level) : 2 ≤ l.T := by
  have hb : (32 : ℝ) ≤ l.b := by exact_mod_cast l.large
  linarith only [l.five_hundred_mul_b_lt_T, hb]

private theorem exp_four_lt_two_pow_seven : exp 4 < (2 : ℝ) ^ (7 : ℝ) := by
  calc
    exp 4 = exp 1 ^ 4 := by rw [← exp_ofNat_mul, mul_one]
    _ < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ exp_one_lt_three (exp_pos _).le (by norm_num)
    _ < _ := by norm_num

theorem allowance_factor_le (l : Level) :
    72 * exp (4 * (l.T + 1)) * (2 : ℝ) ^ (-16 * l.T) ≤ (2 : ℝ) ^ (-l.T) := by
  have hT := l.two_le_T
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have h₇₂ : (72 : ℝ) ≤ 2 ^ (7 : ℝ) := by norm_num
  calc
    _ ≤ 2 ^ (7 : ℝ) * (2 ^ (7 : ℝ)) ^ (l.T + 1) * (2 : ℝ) ^ (-16 * l.T) := by
      rw [exp_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h₇₂
        (rpow_le_rpow (exp_pos _).le exp_four_lt_two_pow_seven.le (by linarith))
        (by positivity) (by positivity)) (by positivity)
    _ = 2 ^ (7 + 7 * (l.T + 1) + -16 * l.T) := by
      rw [← rpow_mul h₂.le, ← rpow_add h₂, ← rpow_add h₂]
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem two_pow_neg_T_le (l : Level) : (2 : ℝ) ^ (-l.T) ≤ l.ε ^ 500 := by
  rw [l.ε_pow_eq_rpow]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  exact neg_le_neg (by exact_mod_cast l.five_hundred_mul_b_lt_T.le)

end Level

theorem Input.lintegral_extendedD_le_ε_pow (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) :
    (∫⁻ y in l.extendedBox, ENNReal.ofReal (extendedD f p y)) ≤
      ENNReal.ofReal (l.ε ^ 500) := by
  calc
    _ ≤ ENNReal.ofReal (72 * exp (4 * (l.T + 1))) * A f p := hf.lintegral_extendedD_le l
    _ ≤ ENNReal.ofReal (72 * exp (4 * (l.T + 1)) * (2 : ℝ) ^ (-16 * l.T)) := by
      conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left hA zero_le
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-l.T)) := ENNReal.ofReal_le_ofReal l.allowance_factor_le
    _ ≤ _ := ENNReal.ofReal_le_ofReal l.two_pow_neg_T_le

theorem Input.integral_extendedD_le_of_subset (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T)))
    {S : Set Triple} (hS : S ⊆ l.extendedBox) :
    (∫ y in S, extendedD f p y) ≤ l.ε ^ 500 := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have hi := (hf.integrableOn_extendedD l hfin).mono_set hS
  rw [← ENNReal.ofReal_le_ofReal_iff (pow_nonneg l.ε_pos.le _),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (extendedD_nonneg f p))]
  exact (lintegral_mono_set hS).trans (hf.lintegral_extendedD_le_ε_pow l hA)

end DelaunayDirect.WeakPrice.Repair
