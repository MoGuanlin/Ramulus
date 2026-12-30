module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open MeasureTheory MeasureTheory.Measure Metric Set Filter ContinuousLinearMap Module
open scoped NNReal Convolution

def unitDiskBump : ContDiffBump (0 : Pt) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def mollify (U η : Pt → ℝ) (p : Pt) : ℝ :=
  ∫ v, unitDiskBump.normed volume v * U (p - η p • v)

variable {U η : Pt → ℝ}

theorem mollify_eq_of_radius_zero {p : Pt} (hp : η p = 0) :
    mollify U η p = U p := by
  simp only [mollify, hp, zero_smul, sub_zero, integral_mul_const,
    unitDiskBump.integral_normed, one_mul]

private theorem integrable_average (hU : Continuous U) (η : Pt → ℝ) (p : Pt) :
    Integrable (fun v => unitDiskBump.normed volume v * U (p - η p • v)) volume := by
  have hc : Continuous (fun v => U (p - η p • v)) := by fun_prop
  exact (unitDiskBump.continuous_normed.mul hc).integrable_of_hasCompactSupport
    (unitDiskBump.hasCompactSupport_normed.mul_right (f' := fun v => U (p - η p • v)))

private theorem norm_lt_one_of_density_ne {v : Pt} (hv : unitDiskBump.normed volume v ≠ 0) :
    ‖v‖ < 1 := by
  change v ∈ Function.support (unitDiskBump.normed volume) at hv
  rw [unitDiskBump.support_normed_eq, mem_ball_zero_iff] at hv
  exact hv

theorem lipschitzWith_mollify {A B : ℝ≥0} (hU : LipschitzWith A U) (hη : LipschitzWith B η) :
    LipschitzWith (A * (1 + B)) (mollify U η) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [dist_eq_norm, mollify, mollify, ← integral_sub
    (integrable_average hU.continuous η p) (integrable_average hU.continuous η q)]
  let M := (↑(A * (1 + B)) : ℝ) * dist p q
  calc
    _ ≤ ∫ v, unitDiskBump.normed volume v * M := by
      apply norm_integral_le_of_norm_le (unitDiskBump.integrable_normed.mul_const M)
      refine Eventually.of_forall fun v => ?_
      by_cases hv : unitDiskBump.normed volume v = 0
      · simp [hv]
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (unitDiskBump.nonneg_normed v)]
      apply mul_le_mul_of_nonneg_left _ (unitDiskBump.nonneg_normed v)
      rw [← dist_eq_norm]
      refine (hU.dist_le_mul _ _).trans ?_
      simp only [M, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, mul_assoc, add_mul, one_mul]
      apply mul_le_mul_of_nonneg_left _ A.coe_nonneg
      refine (dist_sub_sub_le ..).trans (add_le_add le_rfl ?_)
      rw [dist_eq_norm, ← sub_smul, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_lt_one_of_density_ne hv).le).trans
        (by rw [← dist_eq_norm]; exact hη.dist_le_mul p q)
    _ = M := by rw [integral_mul_const, unitDiskBump.integral_normed, one_mul]

private def kernel (r : ℝ) (z : Pt) : ℝ :=
  (r ^ finrank ℝ Pt)⁻¹ * unitDiskBump.normed volume (r⁻¹ • z)

private theorem mollify_eq_convolution (U : Pt → ℝ) {p : Pt} (hp : 0 < η p) :
    mollify U η p = (kernel (η p) ⋆[lsmul ℝ ℝ, volume] U) p := by
  have h := integral_comp_inv_smul_of_nonneg volume
    (fun v : Pt => unitDiskBump.normed volume v * U (p - η p • v)) hp.le
  simp only [smul_inv_smul₀ hp.ne', smul_eq_mul] at h
  simp only [mollify, convolution, lsmul_apply, smul_eq_mul, kernel, mul_assoc,
    integral_const_mul, h, inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]

theorem contDiffOn_mollify {Ω : Set Pt} (ho : IsOpen Ω) (hU : Continuous U)
    (hη : ContDiff ℝ 1 η) (hr : ∀ p ∈ Ω, η p ∈ Ioc (0 : ℝ) 1) :
    ContDiffOn ℝ 1 (mollify U η) Ω := by
  refine ContDiffOn.congr (contDiffOn_convolution_left_with_param_comp
    (n := 1) (μ := volume) (g := fun p => kernel (η p)) (lsmul ℝ ℝ) contDiffOn_id
    ho (isCompact_closedBall (0 : Pt) 1) ?_ hU.locallyIntegrable ?_)
    (fun p hp => mollify_eq_convolution U (hr p hp).1)
  · intro p z hp hz
    refine mul_eq_zero_of_right _ ?_
    contrapose! hz
    have h := norm_lt_one_of_density_ne hz
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hr p hp).1.le,
      inv_mul_lt_iff₀ (hr p hp).1, mul_one] at h
    exact mem_closedBall_zero_iff.mpr (h.le.trans (hr p hp).2)
  · have hd : ContDiffOn ℝ 1 (fun a : Pt × Pt => η a.1) (Ω ×ˢ univ) :=
      hη.comp_contDiffOn contDiffOn_fst
    have hn : ∀ a ∈ Ω ×ˢ (univ : Set Pt), η a.1 ≠ 0 := fun a ha => (hr _ ha.1).1.ne'
    exact ((hd.pow _).inv fun a ha => pow_ne_zero _ (hn a ha)).mul
      (unitDiskBump.contDiff_normed.comp_contDiffOn ((hd.inv hn).smul contDiffOn_snd))

end DelaunayChains.LabelExtension
