module

public import DelaunayDirect.StripConstruction.SwitchKnotLength
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction.SwitchRun

open Real Set

def knotGap (b ρ u : ℝ) : ℝ :=
  Q₀ u * √(1 - 2 * ρ * cos b + ρ ^ 2) + (b - u) * ρ - (1 + ρ)

theorem knotRoot_strictAntiOn (b : ℝ) :
    StrictAntiOn (fun ρ => √(1 - 2 * ρ * cos b + ρ ^ 2)) (Iio (cos b)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio _) (by fun_prop) ?_
  intro ρ hρ
  have hlt : ρ < cos b := interior_subset hρ
  have hp : 0 < 1 - 2 * ρ * cos b + ρ ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne), cos_sq_le_one b]
  have hd : HasDerivAt (fun x => 1 - 2 * x * cos b + x ^ 2) (2 * (ρ - cos b)) ρ := by
    have hi := hasDerivAt_id' ρ
    refine ((((hi.const_mul 2).mul_const (cos b)).const_sub 1).fun_add
      (hi.fun_pow 2)).congr_deriv ?_
    norm_num
    ring
  rw [(hd.sqrt hp.ne').deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hlt))
    (by positivity)

theorem knotGap_strictAntiOn {b u : ℝ} (hb : b ≤ 1) (hu : u ∈ Icc 0 b) :
    StrictAntiOn (fun ρ => knotGap b ρ u) (Iio (cos b)) := by
  intro d hd ρ hρ hlt
  have hQ : 0 < Q₀ u := inv_pos.mpr (sinc_pos (by
    rw [abs_of_nonneg hu.1]
    linarith [hu.2, pi_gt_three]))
  have hroot := mul_lt_mul_of_pos_left (knotRoot_strictAntiOn b hd hρ hlt) hQ
  have hlin := mul_le_mul_of_nonpos_left hlt.le (show b - u - 1 ≤ 0 by linarith [hu.1])
  unfold knotGap
  linarith only [hroot, hlin]

theorem hasDerivAt_Q₀ {u : ℝ} (hu : 0 < u) (hπ : u < π) :
    HasDerivAt Q₀ ((sin u - u * cos u) / sin u ^ 2) u := by
  have hs := sin_pos_of_pos_of_lt_pi hu hπ
  have hd := (hasDerivAt_id' u).fun_div (hasDerivAt_sin u) hs.ne'
  rw [one_mul] at hd
  exact hd.congr_of_eventuallyEq ((eventually_ne_nhds hu.ne').mono fun _ hv =>
    Q₀_of_ne_zero hv)

theorem hasDerivAt_Q₀_deriv {u : ℝ} (hs : 0 < sin u) :
    HasDerivAt (fun v => (sin v - v * cos v) / sin v ^ 2)
      ((u * (1 + cos u ^ 2) - 2 * sin u * cos u) / sin u ^ 3) u := by
  have hn := (hasDerivAt_sin u).fun_sub ((hasDerivAt_id' u).fun_mul (hasDerivAt_cos u))
  refine (hn.fun_div ((hasDerivAt_sin u).fun_pow 2) (pow_ne_zero 2 hs.ne')).congr_deriv ?_
  norm_num
  field_simp
  linear_combination u * sin_sq_add_cos_sq u

theorem Q₀_deriv2_nonneg {u : ℝ} (hu : 0 < u) (hπ : u < π / 2) :
    0 ≤ (u * (1 + cos u ^ 2) - 2 * sin u * cos u) / sin u ^ 3 := by
  have hs := sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hc := cos_nonneg_of_mem_Icc ⟨by linarith, hπ.le⟩
  refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
  calc
    _ ≤ 2 * u * cos u := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sin_le hu.le) (by norm_num)) hc
    _ ≤ _ := by linarith [mul_nonneg hu.le (sq_nonneg (1 - cos u))]

theorem convexOn_Q₀ {b : ℝ} (hb : b ≤ π / 2) : ConvexOn ℝ (Icc 0 b) Q₀ := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun u => (sin u - u * cos u) / sin u ^ 2)
    (f'' := fun u => (u * (1 + cos u ^ 2) - 2 * sin u * cos u) / sin u ^ 3) ?_ ?_ ?_ ?_
  · intro u hu
    have hs := sinc_pos (x := u) (by rw [abs_of_nonneg hu.1]; linarith [hu.2, pi_pos])
    exact (continuous_sinc.continuousAt.inv₀ hs.ne').continuousWithinAt
  all_goals
    rw [interior_Icc]
    intro u hu
    have hπ := hu.2.trans_le hb
  · exact (hasDerivAt_Q₀ hu.1 (by linarith [hu.1])).hasDerivWithinAt
  · exact (hasDerivAt_Q₀_deriv
      (sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.1]))).hasDerivWithinAt
  · exact Q₀_deriv2_nonneg hu.1 hπ

theorem convexOn_knotGap {b : ℝ} (hb : b ≤ π / 2) (ρ : ℝ) :
    ConvexOn ℝ (Icc 0 b) (knotGap b ρ) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a c ha hc hac => ?_⟩
  have h := (convexOn_Q₀ hb).2 hx hy ha hc hac
  simp only [knotGap, smul_eq_mul] at h ⊢
  linear_combination √(1 - 2 * ρ * cos b + ρ ^ 2) * h + (1 + ρ - b * ρ) * hac

end DelaunayDirect.StripConstruction.SwitchRun
