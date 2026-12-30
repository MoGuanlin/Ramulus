module

public import DelaunayDirect.UpperDirect.TerminalUnitVelocity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement.UnitTransit

open Real Set MeasureTheory

variable {α ψ s t b c γ : ℝ} (p : UnitTransit α ψ)

theorem deriv_angle_le (ht : t ∈ Icc 0 1) :
    deriv p.angle t ≤ dist p.Y p.X ^ 2 / transitDet p.X p.Y := by
  rw [le_div_iff₀ p.det_pos, ← p.radius_sq_mul_deriv_angle ht, mul_left_comm, ← sq, ← mul_pow]
  exact pow_le_pow_left₀ (mul_pos (p.radius_pos ht) (p.deriv_angle_pos ht)).le
    (p.radius_mul_deriv_angle_le_dist ht) 2

theorem dist_angle_bounds (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    transitDet p.X p.Y * dist s t ≤ dist (p.angle s) (p.angle t) ∧
      dist (p.angle s) (p.angle t) ≤ dist p.Y p.X ^ 2 / transitDet p.X p.Y * dist s t := by
  have hc := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1
  obtain ⟨u, hu, he⟩ := domain_mvt (fun _ h =>
    (p.hasDerivAt_angle h).differentiableAt.hasDerivAt.hasFDerivAt.hasFDerivWithinAt) hc ht hs
  have hm := hc.segment_subset ht hs hu
  have h : p.angle s - p.angle t = deriv p.angle u * (s - t) := he.trans (mul_comm _ _)
  rw [Real.dist_eq, Real.dist_eq, h, abs_mul, abs_of_pos (p.deriv_angle_pos hm)]
  exact ⟨mul_le_mul_of_nonneg_right (p.det_lt_deriv_angle hm).le (abs_nonneg _),
    mul_le_mul_of_nonneg_right (p.deriv_angle_le hm) (abs_nonneg _)⟩

theorem lipschitzOnWith_angle :
    LipschitzOnWith (Real.toNNReal (dist p.Y p.X ^ 2 / transitDet p.X p.Y)) p.angle (Icc 0 1) :=
  LipschitzOnWith.of_dist_le' fun _ hs _ ht => (p.dist_angle_bounds hs ht).2

def angleInv : ℝ → ℝ := Function.invFunOn p.angle (Icc 0 1)

theorem bijOn_angle : BijOn p.angle (Icc 0 1) (Icc α ψ) :=
  ⟨p.mapsTo_angle, p.strictMonoOn_angle.injOn, p.angle_image.ge⟩

theorem invOn_angleInv : InvOn p.angleInv p.angle (Icc 0 1) (Icc α ψ) :=
  p.bijOn_angle.invOn_invFunOn

theorem mapsTo_angleInv : MapsTo p.angleInv (Icc α ψ) (Icc 0 1) :=
  p.bijOn_angle.surjOn.mapsTo_invFunOn

theorem lipschitzOnWith_angleInv :
    LipschitzOnWith (Real.toNNReal (transitDet p.X p.Y)⁻¹) p.angleInv (Icc α ψ) := by
  refine LipschitzOnWith.of_dist_le' fun u hu v hv => ?_
  rw [le_inv_mul_iff₀ p.det_pos]
  have h := (p.dist_angle_bounds (p.mapsTo_angleInv hu) (p.mapsTo_angleInv hv)).1
  rwa [p.invOn_angleInv.2 hu, p.invOn_angleInv.2 hv] at h

private theorem volume_image_le {g : ℝ → ℝ} {K : ℝ} {E : Set ℝ}
    (h : LipschitzOnWith (Real.toNNReal K) g E) :
    volume (g '' E) ≤ ENNReal.ofReal K * volume E := by
  simpa only [hausdorffMeasure_real, ENNReal.rpow_one, ENNReal.ofReal] using
    h.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1)

theorem volume_preimage_angle_le (E : Set ℝ) :
    volume.restrict (Icc 0 1) (p.angle ⁻¹' E) ≤
      ENNReal.ofReal (transitDet p.X p.Y)⁻¹ * volume.restrict (Icc α ψ) E := by
  have he : p.angleInv '' (E ∩ Icc α ψ) = p.angle ⁻¹' E ∩ Icc 0 1 := by
    rw [← p.angle_image, ← image_preimage_inter, p.invOn_angleInv.1.image_image' inter_subset_right]
  rw [Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc, ← he]
  exact volume_image_le (p.lipschitzOnWith_angleInv.mono inter_subset_right)

theorem volume_preimage_angle_eq_zero_iff (E : Set ℝ) :
    volume.restrict (Icc 0 1) (p.angle ⁻¹' E) = 0 ↔ volume.restrict (Icc α ψ) E = 0 := by
  constructor
  · intro h
    rw [Measure.restrict_apply' measurableSet_Icc] at h ⊢
    have hle := volume_image_le (p.lipschitzOnWith_angle.mono
      (show p.angle ⁻¹' E ∩ Icc 0 1 ⊆ _ from inter_subset_right))
    rw [image_preimage_inter, p.angle_image, h, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  · intro h
    have hle := p.volume_preimage_angle_le E
    rw [h, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle

theorem ae_angle_iff {P : ℝ → Prop} :
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), P (p.angle t)) ↔
      ∀ᵐ φ ∂volume.restrict (Icc α ψ), P φ := by
  rw [ae_iff, ae_iff]
  exact p.volume_preimage_angle_eq_zero_iff {φ | ¬ P φ}

theorem ae_unitLabel_angle (b c : ℝ) :
    let g := unitLabel α ψ b c
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt g (deriv g (p.angle t)) (p.angle t) ∧ |deriv g (p.angle t)| ≤ 1 :=
  p.ae_angle_iff.mpr (ae_restrict_of_ae (ae_hasDerivAt_unitLabel α ψ b c))

theorem lipschitzOnWith_unitSlope_comp_angle (hl : UnitLabelBounds α ψ b c) (hγ : 0 ≤ γ) :
    LipschitzOnWith (Real.toNNReal (2 * γ / min (sin α) (sin ψ)) *
      Real.toNNReal (dist p.Y p.X ^ 2 / transitDet p.X p.Y))
      (unitSlope (unitLabel α ψ b c) γ ∘ p.angle) (Icc 0 1) :=
  (hl.lipschitzOnWith_unitSlope hγ).comp p.lipschitzOnWith_angle p.mapsTo_angle

theorem hasDerivAt_unitSlope_comp_angle {g : ℝ → ℝ} {d : ℝ} (ht : t ∈ Icc 0 1)
    (hg : HasDerivAt g d (p.angle t)) (γ : ℝ) :
    let k := unitSlope g γ ∘ p.angle
    HasDerivAt k ((γ * d - cos (p.angle t) * k t) / sin (p.angle t) * deriv p.angle t) t :=
  (hasDerivAt_unitSlope hg (p.angle_mem ht) γ).comp t
    (p.hasDerivAt_angle ht).differentiableAt.hasDerivAt

theorem ae_hasDerivAt_unitSlope_comp_angle (b c : ℝ) :
    let g := unitLabel α ψ b c
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |deriv g (p.angle t)| ≤ 1 ∧
      ∀ γ : ℝ, let k := unitSlope g γ ∘ p.angle
        HasDerivAt k ((γ * deriv g (p.angle t) - cos (p.angle t) * k t) /
          sin (p.angle t) * deriv p.angle t) t := by
  filter_upwards [p.ae_unitLabel_angle b c, ae_restrict_mem measurableSet_Icc] with t hg ht
  exact ⟨hg.2, p.hasDerivAt_unitSlope_comp_angle ht hg.1⟩

end DelaunayDirect.TerminalRefinement.UnitTransit
