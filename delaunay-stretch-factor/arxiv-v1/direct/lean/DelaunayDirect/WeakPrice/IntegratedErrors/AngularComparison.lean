module

public import DelaunayDirect.WeakPrice.IntegratedErrors.Trilinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set

variable {ρ t s z V : ℝ} {v : ℝ × ℝ}

private theorem abs_sub_le_of_deriv_bound {g : ℝ → ℝ} {C : ℝ} (hg : Differentiable ℝ g)
    (hb : ∀ x, |deriv g x| ≤ C) (x y : ℝ) : |g x - g y| ≤ C * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ => hg u)
      (fun u _ => (Real.norm_eq_abs _).trans_le (hb u)) (mem_univ y) (mem_univ x)

theorem abs_l_sub_le (x y : ℝ) : |l x - l y| ≤ 4 * |x - y| :=
  abs_sub_le_of_deriv_bound (fun u => (hasDerivAt_l u).differentiableAt) abs_deriv_l_le x y

theorem abs_c_sub_le (x y : ℝ) : |c x - c y| ≤ 4 * |x - y| :=
  abs_sub_le_of_deriv_bound (fun u => (hasDerivAt_c u).differentiableAt) abs_deriv_c_le x y

theorem upperSemicircle_bounds (hv : v ∈ upperSemicircle) :
    |v.1| ≤ 1 ∧ v.2 ∈ Icc 0 1 := by
  refine ⟨(sq_le_one_iff_abs_le_one _).mp ?_, hv.2, (sq_le_one_iff₀ hv.2).mp ?_⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hv.1
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hv.1

theorem abs_H_zero_sub_le {u d : ℝ} (hv : v ∈ upperSemicircle) (hz : z ∈ Icc 0 1)
    (hV : 0 ≤ V) (hl : |l t - l u| ≤ d) (hc : |c t - c u| ≤ d) (k F K Z : ℝ) :
    |H v (t, k, z) F 0 K Z V - H v (u, k, z) F 0 K Z V| ≤
      d * (|Z| + V + |F - k * K - z * Z|) := by
  obtain ⟨hv₁, hv₂⟩ := upperSemicircle_bounds hv
  have hd := (abs_nonneg _).trans hl
  have hZ : |z * (Z * v.1 - V)| ≤ |Z| + V := by
    rw [abs_mul, abs_of_nonneg hz.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_of_nonneg hV]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hv₁) le_rfl
  have hF : |(F - k * K - z * Z) * v.2| ≤ |F - k * K - z * Z| := by
    rw [abs_mul, abs_of_nonneg hv₂.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hv₂.2
  calc
    _ = |(l t - l u) * (z * (Z * v.1 - V)) +
        (c t - c u) * ((F - k * K - z * Z) * v.2)| := by
      congr 1
      simp only [H, angular]
      ring
    _ ≤ _ := by
      rw [mul_add d]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul hl hZ (abs_nonneg _) hd
      · rw [abs_mul]
        exact mul_le_mul hc hF (abs_nonneg _) hd

end DelaunayDirect.WeakPrice.IntegratedErrors
