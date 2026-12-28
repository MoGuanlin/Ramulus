module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Function MeasureTheory

def β (v : ℝ) : ℝ := 35 / 32 * max (1 - v ^ 2) 0 ^ 3

theorem β_even : Function.Even β := by intro v; simp [β]
theorem β_nonneg (v : ℝ) : 0 ≤ β v := by unfold β; positivity

theorem β_support : support β ⊆ Ioo (-1) 1 := by
  intro v hv
  by_contra h
  rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one] at h
  exact hv (by simp [β, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))])

private theorem posPower (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ (n + 1)) (↑(n + 1) * max x 0 ^ n) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [max_eq_right hx.le, zero_pow hn, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self, zero_pow hn, mul_zero]
    rw [← hasDerivWithinAt_univ, ← @Iic_union_Ici ℝ _ 0]
    have hd : HasDerivAt (fun y : ℝ => y ^ (n + 1)) 0 0 := by
      simpa [zero_pow hn] using hasDerivAt_pow (n + 1) (0 : ℝ)
    apply HasDerivWithinAt.union
    · exact (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun y hy => by simp [max_eq_right (show y ≤ 0 from hy)]) le_rfl
    · exact hd.hasDerivWithinAt.congr_of_mem (fun y hy => by rw [max_eq_left hy]) le_rfl
  · rw [max_eq_left hx.le]
    apply (hasDerivAt_pow (n + 1) x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [max_eq_left hy.le]

theorem hasDerivAt_β (v : ℝ) :
    HasDerivAt β (-(105 / 16) * v * max (1 - v ^ 2) 0 ^ 2) v := by
  convert ((posPower 2 (by decide) _).comp v
    ((hasDerivAt_pow 2 v).const_sub 1)).const_mul (35 / 32) using 1
  · rfl
  · norm_num [Function.comp_def]; ring

theorem deriv_β : deriv β = fun v => -(105 / 16) * v * max (1 - v ^ 2) 0 ^ 2 :=
  funext fun v => (hasDerivAt_β v).deriv

theorem hasDerivAt_deriv_β (v : ℝ) :
    HasDerivAt (deriv β) (105 / 16 * (4 * v ^ 2 * max (1 - v ^ 2) 0 -
      max (1 - v ^ 2) 0 ^ 2)) v := by
  rw [deriv_β]
  convert ((hasDerivAt_id' v).const_mul (-(105 / 16))).mul
    ((posPower 1 (by decide) _).comp v ((hasDerivAt_pow 2 v).const_sub 1)) using 1
  · rfl
  · norm_num [Function.comp_def]; ring

@[fun_prop] theorem β_contDiff : ContDiff ℝ 2 β := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun v => (hasDerivAt_β v).differentiableAt,
    by intro h; contradiction, contDiff_one_iff_deriv.mpr
      ⟨fun v => (hasDerivAt_deriv_β v).differentiableAt, ?_⟩⟩
  rw [funext fun v => (hasDerivAt_deriv_β v).deriv]
  fun_prop

theorem β_bounds (v : ℝ) :
    |β v| ≤ 2 ∧ |deriv β v| ≤ 7 ∧ |deriv (deriv β) v| ≤ 40 := by
  rw [(hasDerivAt_deriv_β v).deriv, (hasDerivAt_β v).deriv, abs_of_nonneg (β_nonneg v), β]
  rcases le_total 1 (v ^ 2) with h | h
  · norm_num [max_eq_right (sub_nonpos.mpr h)]
  have hm : 0 ≤ 1 - v ^ 2 := sub_nonneg.mpr h
  have hu : 1 - v ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg v)
  rw [max_eq_left hm, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16), abs_pow, abs_of_nonneg hm, abs_le]
  have hv := (sq_le_one_iff_abs_le_one v).mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [pow_le_one₀ hm hu (n := 3)]
  · exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hm hu)).trans (by linarith)
  · nlinarith [mul_nonneg (sq_nonneg v) hm, pow_le_one₀ hm hu (n := 2)]
  · nlinarith [mul_le_of_le_one_right (sq_nonneg v) hu]

open intervalIntegral in
theorem integral_β : ∫ v, β v = 1 := by
  let F (v : ℝ) := (v - v ^ 3 + v ^ 5 * (3 / 5) - v ^ 7 / 7) * (35 / 32)
  rw [← integral_eq_integral_of_support_subset (β_support.trans Ioo_subset_Ioc_self)]
  have hd : ∀ v ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (β v) v := by
    intro v hv
    rw [uIcc_of_le (by norm_num), mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one] at hv
    rw [β, max_eq_left (sub_nonneg.mpr hv)]
    convert ((((hasDerivAt_id' v).sub (hasDerivAt_pow 3 v)).add
      ((hasDerivAt_pow 5 v).mul_const (3 / 5))).sub
        ((hasDerivAt_pow 7 v).div_const 7)).mul_const (35 / 32) using 1
    norm_num; ring
  rw [integral_eq_sub_of_hasDerivAt hd (β_contDiff.continuous.intervalIntegrable ..)]
  norm_num [F]

open intervalIntegral in
theorem integral_abs_deriv_β : ∫ v, |deriv β v| = 2 * β 0 := by
  have hs : support (fun v => |deriv β v|) ⊆ Ioc (-1) 1 := by
    intro v hv
    by_contra h
    have he : 1 ≤ v ^ 2 := le_of_not_gt fun h' =>
      h (Ioo_subset_Ioc_self (abs_lt.mp ((sq_lt_one_iff_abs_lt_one v).mp h')))
    exact hv (by simp [deriv_β, max_eq_right (sub_nonpos.mpr he)])
  have hc := (β_contDiff.continuous_deriv (by decide)).abs
  rw [← integral_eq_integral_of_support_subset hs,
    ← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1)]
  rw [integral_eq_sub_of_hasDerivAt (f := β) _ (hc.intervalIntegrable (-1) 0),
    integral_eq_sub_of_hasDerivAt (f := fun x => -β x) _ (hc.intervalIntegrable 0 1)]
  · norm_num [β]
  · intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h : 0 ≤ x := hx.1
    have hd : deriv β x ≤ 0 := by
      rw [deriv_β]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h) (sq_nonneg _)
    rw [abs_of_nonpos hd]
    exact ((hasDerivAt_β x).differentiableAt.hasDerivAt).neg
  · intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hd : 0 ≤ deriv β x := by
      rw [deriv_β]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hx.2) (sq_nonneg _)
    rw [abs_of_nonneg hd]
    exact (hasDerivAt_β x).differentiableAt.hasDerivAt

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
