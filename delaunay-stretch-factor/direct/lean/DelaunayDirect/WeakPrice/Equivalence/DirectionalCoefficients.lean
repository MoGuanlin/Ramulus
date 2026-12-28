module

public import DelaunayDirect.WeakPrice.Equivalence.DirectionalAverage
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set Metric MeasureTheory
open scoped NNReal

variable {V δ d : ℝ} {L : ℝ≥0} {w g : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)}
  {y z : ℝ × ℝ} {μ : Measure (ℝ × ℝ)}

private theorem unit_product_sub_le {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  refine (abs_sub_le _ (c * b) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

private theorem angle_sub_le (y z : ℝ × ℝ) : |y.1 - z.1| ≤ dist y z := by
  rw [Prod.dist_eq, ← Real.dist_eq]
  exact le_max_left _ _

private theorem cos_mul_sub_le (hy : |y.2| ≤ 1) (z : ℝ × ℝ) :
    |cos y.1 * y.2 - cos z.1 * z.2| ≤ 2 * dist y z := by
  rw [two_mul]
  refine (unit_product_sub_le hy (abs_cos_le_one z.1)).trans (add_le_add
    ((abs_cos_sub_cos_le _ _).trans (angle_sub_le y z)) ?_)
  rw [Prod.dist_eq, ← Real.dist_eq]
  exact le_max_right _ _

theorem abs_normalSpeed_sub_le (hy : |y.2| ≤ 1) (z : ℝ × ℝ) :
    |normalSpeed y.1 y.2 - normalSpeed z.1 z.2| ≤ 4 * dist y z := by
  have hs := (abs_sin_sub_sin_le _ _).trans (angle_sub_le y z)
  have hc : |cos y.1 * y.2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hy
  rw [normalSpeed, normalSpeed, mul_sub, mul_sub, mul_one, mul_one, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add hs
    ((unit_product_sub_le hc (abs_sin_le_one _)).trans
      (add_le_add hs (cos_mul_sub_le hy z)))).trans_eq ?_)
  ring

theorem abs_markSpeed_sub_le (hy : |y.2| ≤ 1) (z : ℝ × ℝ) (ν : ℝ) :
    |markSpeed y.1 y.2 ν - markSpeed z.1 z.2 ν| ≤ 6 * dist y z := by
  have hn (a r : ℝ) : markSpeed a r ν = ‖(⟨normalSpeed a r, ν - cos a ^ 2⟩ : ℂ)‖ := by
    rw [markSpeed, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]
  have hc := (abs_cos_sub_cos_le _ _).trans (angle_sub_le y z)
  rw [hn, hn]
  refine (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  change |normalSpeed y.1 y.2 - normalSpeed z.1 z.2| +
    |ν - cos y.1 ^ 2 - (ν - cos z.1 ^ 2)| ≤ _
  rw [sub_sub_sub_cancel_left, abs_sub_comm (cos z.1 ^ 2), sq, sq]
  refine (add_le_add (abs_normalSpeed_sub_le hy z)
    ((unit_product_sub_le (abs_cos_le_one _) (abs_cos_le_one _)).trans
      (add_le_add hc hc))).trans_eq ?_
  ring

def directionalResidual (V ν : ℝ) (g : ℝ → ℝ → ℝ) (y z : ℝ × ℝ) : ℝ :=
  cos y.1 * Function.uncurry g z + sin y.1 * deriv (fun a => g a z.2) z.1 +
    (ν - cos y.1 * y.2) * deriv (g z.1) z.2 + (V * markSpeed y.1 y.2 ν - 1)

theorem directionalResidual_self (V ν : ℝ) (g : ℝ → ℝ → ℝ) (y : ℝ × ℝ) :
    directionalResidual V ν g y y = JRate g y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  unfold directionalResidual Function.uncurry JRate
  ring

def directionalErrorConstant (V : ℝ) (L : ℝ≥0) : ℝ := 1 + 7 * V + 3 * L

theorem le_directionalErrorConstant (hV : 0 ≤ V) (L : ℝ≥0) :
    (L : ℝ) ≤ directionalErrorConstant V L := by
  unfold directionalErrorConstant
  linarith only [L.coe_nonneg, hV]

namespace DirectionalExtensionOn

variable (hg : DirectionalExtensionOn w g K δ L)
include hg

theorem coefficient_bound (hw : Candidate V w) (hy : y ∈ cthickening δ K)
    (hz : z ∈ cthickening δ K) (ν : ℝ) :
    |directionalResidual V ν g y z - directionalResidual V ν g z z| ≤
      directionalErrorConstant V L * dist y z := by
  have hr := (abs_lt.mpr (hg.inside hy).2).le
  have hV := zero_le_one.trans hw.1.1
  obtain ⟨ha, hp⟩ := hg.abs_derivs_le z
  have add_bound {a b A B : ℝ} (h : |a| ≤ A) (h' : |b| ≤ B) : |a + b| ≤ A + B :=
    (abs_add_le _ _).trans (add_le_add h h')
  have mul_bound {a b A B : ℝ} (h : |a| ≤ A) (h' : |b| ≤ B) : |a * b| ≤ A * B :=
    (abs_mul _ _).trans_le (mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h))
  have hval := mul_bound ((abs_cos_sub_cos_le _ _).trans (angle_sub_le y z)) (hg.abs_le hw hz)
  have hang := mul_bound ((abs_sin_sub_sin_le _ _).trans (angle_sub_le y z)) ha
  have hpos := mul_bound ((abs_sub_comm _ _).trans_le (cos_mul_sub_le hr z)) hp
  have hspeed := mul_bound (abs_markSpeed_sub_le hr z ν) (abs_of_nonneg hV).le
  calc
    _ = |(cos y.1 - cos z.1) * Function.uncurry g z +
        (sin y.1 - sin z.1) * deriv (fun a => g a z.2) z.1 +
        (cos z.1 * z.2 - cos y.1 * y.2) * deriv (g z.1) z.2 +
        (markSpeed y.1 y.2 ν - markSpeed z.1 z.2 ν) * V| := by
      unfold directionalResidual
      congr 1
      ring
    _ ≤ dist y z * (1 + V) + dist y z * L + 2 * dist y z * L + 6 * dist y z * V :=
      add_bound (add_bound (add_bound hval hang) hpos) hspeed
    _ = _ := by unfold directionalErrorConstant; ring

theorem ae_le_directionalResidual (hw : Candidate V w) (ht : DirectionalTests V w)
    (hμ : μ ≪ volume.restrict (closedBall 0 d)) (hy : y ∈ K) (hd : d < δ) :
    ∀ᵐ h ∂μ, ∀ ν : ℝ, -(directionalErrorConstant V L * d) ≤
      directionalResidual V ν g y (y - h) := by
  have hC := L.coe_nonneg.trans (le_directionalErrorConstant (zero_le_one.trans hw.1.1) L)
  filter_upwards [(hg.ae_tests_sub ht hy hd).filter_mono hμ.ae_le,
    ae_mem_shiftBall hμ] with h htest hh
  intro ν
  have hdist : dist (y - h) y ≤ d :=
    (dist_self_sub_left y h).trans_le (mem_closedBall_zero_iff.mp hh)
  have hz := mem_cthickening_of_dist_le _ _ δ K hy (hdist.trans hd.le)
  have he := hg.coefficient_bound hw (self_subset_cthickening K hy) hz ν
  rw [dist_comm] at he
  have h₀ : 0 ≤ directionalResidual V ν g (y - h) (y - h) := by
    rw [directionalResidual_self]
    exact htest.2 ν
  exact (_root_.abs_le.mp (he.trans (mul_le_mul_of_nonneg_left hdist hC))).1.trans
    (sub_le_self _ h₀)

variable [IsProbabilityMeasure μ]

theorem integral_directionalResidual (hμ : μ ≪ volume.restrict (closedBall 0 d))
    (V ν : ℝ) (y : ℝ × ℝ) :
    Integrable (fun h => directionalResidual V ν g y (y - h)) μ ∧
      (∫ h, directionalResidual V ν g y (y - h) ∂μ) =
        JRate (directionalAverage g μ) y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  obtain ⟨ia, ir⟩ := hg.integrable_derivs_sub (μ := μ) y
  have iw := (hg.integrable_uncurry_sub hμ y).const_mul (cos y.1)
  have ix := ia.const_mul (sin y.1)
  have ip := ir.const_mul (ν - cos y.1 * y.2)
  have ic := integrable_const (μ := μ) (V * markSpeed y.1 y.2 ν - 1)
  have iwx := iw.fun_add ix
  have iwxp := iwx.fun_add ip
  refine ⟨iwxp.fun_add ic, ?_⟩
  obtain ⟨ha, hr⟩ := hg.derivs_directionalAverage hμ y
  rw [← directionalResidual_self]
  simp only [directionalResidual, uncurry_directionalAverage, ha, hr]
  rw [integral_add iwxp ic, integral_add iwx ip, integral_add iw ix]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

theorem directionalAverage_extension_bound (hw : Candidate V w) (ht : DirectionalTests V w)
    (hμ : μ ≪ volume.restrict (closedBall 0 d)) (hy : y ∈ K) (hd : d < δ) (ν : ℝ) :
    -(directionalErrorConstant V L * d) ≤
      JRate (directionalAverage g μ) y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  obtain ⟨hi, he⟩ := hg.integral_directionalResidual hμ V ν y
  have h := integral_mono_ae (integrable_const _) hi
    ((hg.ae_le_directionalResidual hw ht hμ hy hd).mono fun _ h' => h' ν)
  rwa [integral_const, probReal_univ, one_smul, he] at h

theorem directionalAverage_bound (hw : Candidate V w) (ht : DirectionalTests V w)
    (hμ : μ ≪ volume.restrict (closedBall 0 d)) (hy : y ∈ K) (hd : d ∈ Ioo 0 δ) (ν : ℝ) :
    -(directionalErrorConstant V L * d) ≤
      JRate (directionalAverage w μ) y.1 y.2 ν + V * markSpeed y.1 y.2 ν := by
  have he := hg.average hμ hd
  rw [← he.JRate_eq (self_subset_thickening he.pos K hy) ν]
  exact hg.directionalAverage_extension_bound hw ht hμ hy hd.2 ν

end DirectionalExtensionOn

theorem Candidate.exists_directionalAverage_bounds (hw : Candidate V w) (hD : Differential V w)
    (hK : IsCompact K) (hsub : K ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1) :
    ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∀ d ∈ Ioo 0 δ, ∀ {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ],
      μ ≪ volume.restrict (closedBall 0 d) → ∀ y ∈ K,
        DifferentiableAt ℝ (Function.uncurry (directionalAverage w μ)) y ∧
        |Function.uncurry (directionalAverage w μ) y - Function.uncurry w y| ≤ C * d ∧
        ∀ ν : ℝ, -(C * d) ≤ JRate (directionalAverage w μ) y.1 y.2 ν +
          V * markSpeed y.1 y.2 ν := by
  obtain ⟨δ, L, g, hg⟩ := hw.exists_directionalExtension hK hsub
  have hL := le_directionalErrorConstant (zero_le_one.trans hw.1.1) L
  refine ⟨δ, hg.pos, _, L.coe_nonneg.trans hL, fun d hd μ _ hμ y hy => ?_⟩
  exact ⟨(hg.hasFDerivAt_directionalAverage_on hμ hy hd).differentiableAt,
    (hg.abs_directionalAverage_sub_le_on hμ hy hd.2).trans (mul_le_mul_of_nonneg_right hL hd.1.le),
    hg.directionalAverage_bound hw (hw.differential_iff_directionalTests.mp hD) hμ hy hd⟩

end DelaunayDirect.SaturatedPrice
