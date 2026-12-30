module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination

open Real Set

namespace DelaunayDirect.SaturatedTrials

public theorem apex_bound {V φ : ℝ} (hV : 159 / 100 ≤ V) (hφ : φ ∈ Icc 0 π) :
    π - |π - φ - φ| ≤ V * (sin φ + sin φ) := by
  have bound {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ π / 2) : x ≤ V * sin x := by
    calc
      x = π / 2 * (2 / π * x) := by field_simp
      _ ≤ V * sin x := mul_le_mul (by linarith [pi_lt_d2]) (mul_le_sin hx hy)
        (by positivity) (by linarith)
  rcases le_total φ (π / 2) with h | h
  · linarith [bound hφ.1 h, le_abs_self (π - φ - φ)]
  · have hb := bound (sub_nonneg.mpr hφ.2) (by linarith)
    rw [sin_pi_sub] at hb
    linarith [neg_le_abs (π - φ - φ)]

private theorem halfTurn_bound {u : ℝ} (hu : u ∈ Icc 0 (π / 2)) :
    π / 2 * (1 - cos u) ≤ u * sin u := by
  rcases hu.1.eq_or_lt with h | h
  · simp [← h]
  let f := fun x : ℝ => x * sin x / (1 - cos x)
  have pos {x : ℝ} (hx : x ∈ Ioc 0 (π / 2)) : 0 < 1 - cos x := by
    rw [sub_pos, ← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hx.2, pi_pos]) hx.1
  have hd (x : ℝ) (hx : x ∈ Ioc 0 (π / 2)) :
      HasDerivAt f ((sin x - x) / (1 - cos x)) x := by
    have hn := (pos hx).ne'
    convert ((hasDerivAt_id' x).mul (hasDerivAt_sin x)).div
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)) hn using 1
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination x * sin_sq_add_cos_sq x
  have diff : DifferentiableOn ℝ f (Ioc 0 (π / 2)) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have anti : AntitoneOn f (Ioc 0 (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc ..) diff.continuousOn (diff.mono interior_subset)
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sin_le hx'.1.le)) (pos hx').le
  have hu' : u ∈ Ioc 0 (π / 2) := ⟨h, hu.2⟩
  apply (le_div_iff₀ (pos hu')).mp
  simpa [f] using anti hu' (right_mem_Ioc.mpr pi_div_two_pos) hu.2

public theorem direction_bound {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    π / 2 * (1 - sin φ) ≤ (π / 2 - φ) * cos φ := by
  have h := halfTurn_bound (u := |π / 2 - φ|)
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hφ.2], by linarith [hφ.1]⟩⟩
  rcases le_total 0 (π / 2 - φ) with hp | hp
  · simpa [abs_of_nonneg hp, cos_pi_div_two_sub, sin_pi_div_two_sub] using h
  · simpa only [abs_of_nonpos hp, cos_neg, sin_neg, neg_mul_neg, cos_pi_div_two_sub,
      sin_pi_div_two_sub] using h

public theorem height_change_le {c a i j : ℝ} (h : c ^ 2 + a ^ 2 ≤ 1) (hij : i ≤ j) :
    |(c * cos i + a * sin i) - (c * cos j + a * sin j)| ≤ j - i := by
  let f := fun t => c * cos t + a * sin t
  have hd (t : ℝ) : HasDerivAt f (c * -sin t + a * cos t) t :=
    ((hasDerivAt_cos t).const_mul c).add ((hasDerivAt_sin t).const_mul a)
  have bound (t : ℝ) : ‖deriv f t‖ ≤ 1 := by
    rw [(hd t).deriv, Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ zero_le_one
    linear_combination h + (c ^ 2 + a ^ 2) * sin_sq_add_cos_sq t +
      sq_nonneg (c * cos t + a * sin t)
  have hb := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) (fun t _ => bound t) (mem_univ j) (mem_univ i)
  simpa [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hij), neg_sub, f] using hb

public theorem angle_change_le_cot {i j : ℝ} (hi : i ∈ Ioo 0 π) (hj : j ∈ Ioo 0 π)
    (hij : i ≤ j) : j - i ≤ cos i / sin i - cos j / sin j := by
  let f := fun t => cos t / sin t
  have hd (t : ℝ) (ht : t ∈ Ioo 0 π) :
      HasDerivAt f (-1 / sin t ^ 2) t := by
    convert (hasDerivAt_cos t).div (hasDerivAt_sin t) (sin_pos_of_mem_Ioo ht).ne' using 1
    congr 1
    linarith [sin_sq_add_cos_sq t]
  have diff : DifferentiableOn ℝ f (Ioo 0 π) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have bound (t : ℝ) (ht : t ∈ interior (Ioo 0 π)) : deriv f t ≤ -1 := by
    have ht' := interior_subset ht
    rw [(hd t ht').deriv, div_le_iff₀ (pow_pos (sin_pos_of_mem_Ioo ht') 2)]
    linarith [sin_sq_le_one t]
  have hb := (convex_Ioo ..).image_sub_le_mul_sub_of_deriv_le diff.continuousOn
    (diff.mono interior_subset) bound i hi j hj hij
  dsimp [f] at hb
  linarith

end DelaunayDirect.SaturatedTrials
