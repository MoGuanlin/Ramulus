module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Sweep
public import DelaunayStretch.NumericInterface.RegularDifferential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set
open scoped InnerProductSpace Topology

variable {R : ODERootData} (C : UpperNumericCertificate R) {O : Disk} {a φ θ v m : ℝ}

section Slopes
include C

theorem exists_leftDeriv_g (hv : v ∈ Ioc (-1 : ℝ) 1) :
    ∃ m, R.IncidentSlope v m ∧ HasDerivWithinAt R.g m (Iic v) v := by
  rcases le_or_gt v (-0.42) with hl | hl
  · have h : v ∈ Icc (-1 : ℝ) (-0.42) := ⟨hv.1.le, hl⟩
    exact ⟨_, .inl ⟨h, rfl⟩, (R.hasDerivWithinAt_g_line h).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨hv.1, hl⟩)⟩
  rcases le_or_gt v R.b_star with hr | hr
  · have h : v ∈ Icc (-0.42) R.b_star := ⟨hl.le, hr⟩
    exact ⟨_, .inr (.inl ⟨h, rfl⟩), (R.hasDerivWithinAt_g_poly h).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨hl, hr⟩)⟩
  have h : v ∈ Icc R.b_star 1 := ⟨hr.le, hv.2⟩
  exact ⟨_, .inr (.inr ⟨h, rfl⟩), (C.hasDerivWithinAt_g_analytic h).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE_of_mem ⟨hr, hv.2⟩)⟩

theorem exists_rightDeriv_g (hv : v ∈ Ico (-1 : ℝ) 1) :
    ∃ m, R.IncidentSlope v m ∧ HasDerivWithinAt R.g m (Ici v) v := by
  rcases lt_or_ge v (-0.42) with hl | hl
  · have h : v ∈ Icc (-1 : ℝ) (-0.42) := ⟨hv.1, hl.le⟩
    exact ⟨_, .inl ⟨h, rfl⟩, (R.hasDerivWithinAt_g_line h).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hv.1, hl⟩)⟩
  rcases lt_or_ge v R.b_star with hr | hr
  · have h : v ∈ Icc (-0.42) R.b_star := ⟨hl, hr.le⟩
    exact ⟨_, .inr (.inl ⟨h, rfl⟩), (R.hasDerivWithinAt_g_poly h).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hl, hr⟩)⟩
  have h : v ∈ Icc R.b_star 1 := ⟨hr, hv.2.le⟩
  exact ⟨_, .inr (.inr ⟨h, rfl⟩), (C.hasDerivWithinAt_g_analytic h).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ⟨hr, hv.2⟩)⟩

variable {l : ℝ → ℝ}

theorem hasDerivAt_g_comp_zero (hl : HasDerivAt l 0 θ) (hv : l θ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (R.g ∘ l) 0 θ := by
  obtain ⟨_, _, hL⟩ := exists_leftDeriv_g C (Ioo_subset_Ioc_self hv)
  obtain ⟨_, _, hR⟩ := exists_rightDeriv_g C (Ioo_subset_Ico_self hv)
  have h₁ := hL.comp θ hl.hasDerivWithinAt (mapsTo_preimage l _)
  have h₂ := hR.comp θ hl.hasDerivWithinAt (mapsTo_preimage l _)
  rw [mul_zero] at h₁ h₂
  simpa only [← preimage_union, Iic_union_Ici, preimage_univ, hasDerivWithinAt_univ] using
    h₁.union h₂

theorem exists_rightDeriv_g_comp (hl : HasDerivAt l v θ) (hv : l θ ∈ Ioo (-1 : ℝ) 1) :
    ∃ m, R.IncidentSlope (l θ) m ∧ HasDerivWithinAt (R.g ∘ l) (m * v) (Ici θ) θ := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hl).2
  rcases lt_trichotomy v 0 with hn | rfl | hp
  · obtain ⟨m, hm, hd⟩ := exists_leftDeriv_g C (Ioo_subset_Ioc_self hv)
    refine ⟨m, hm, .Ici_of_Ioi ?_⟩
    apply (hd.comp θ hl.hasDerivWithinAt (mapsTo_preimage l _)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, hs.eventually (eventually_lt_nhds hn)] with t ht hst
    exact ((slope_neg_iff_of_le (le_of_lt ht)).mp hst).le
  · obtain ⟨m, hm⟩ := R.exists_incidentSlope (Ioo_subset_Icc_self hv)
    refine ⟨m, hm, ?_⟩
    rw [mul_zero]
    exact (hasDerivAt_g_comp_zero C hl hv).hasDerivWithinAt
  · obtain ⟨m, hm, hd⟩ := exists_rightDeriv_g C (Ioo_subset_Ico_self hv)
    refine ⟨m, hm, .Ici_of_Ioi ?_⟩
    apply (hd.comp θ hl.hasDerivWithinAt (mapsTo_preimage l _)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, hs.eventually (eventually_gt_nhds hp)] with t ht hst
    exact ((slope_pos_iff_of_le (le_of_lt ht)).mp hst).le

end Slopes

def sweepPrice (R : ODERootData) (O : Disk) (a φ θ : ℝ) : ℝ :=
  halfWidth O θ * R.g (sweepParam O a φ θ)

def sweepPriceRate (R : ODERootData) (O : Disk) (a φ θ m : ℝ) : ℝ :=
  cos θ * R.g (sweepParam O a φ θ) + halfWidth O θ * m * sweepParamSpeed O a φ θ

theorem sweepPriceRate_add_gap_eq_inner (R : ODERootData) (O : Disk) (a φ m : ℝ)
    (hθ : θ ∈ Icc 0 π) :
    1 + sweepPriceRate R O a φ θ m + R.differentialGap (sweepParam O a φ θ) m (-cos θ) =
      ⟪frameVector (sweepDir a φ θ) (√(R.U_star ^ 2 - m ^ 2)) m, sweepVelocity O a φ θ⟫_ℝ := by
  dsimp only [sweepVelocity, sweepPriceRate, ODERootData.differentialGap, Calibration.d]
  rw [inner_frameVector, neg_sq, ← sin_eq_sqrt_one_sub_cos_sq hθ.1 hθ.2]
  ring

private theorem norm_slope_frame (ψ : ℝ) (hm : |m| ≤ R.U_star) :
    ‖frameVector ψ (√(R.U_star ^ 2 - m ^ 2)) m‖ = R.U_star := by
  have hsq : m ^ 2 ≤ R.U_star ^ 2 := sq_le_sq.mpr (hm.trans (le_abs_self _))
  apply (sq_eq_sq₀ (norm_nonneg _) R.U_star_pos.le).mp
  rw [norm_frameVector_sq, sq_sqrt (sub_nonneg.mpr hsq), sub_add_cancel]

include C

theorem sweepPriceRate_add_gap_le (hθ : θ ∈ Ico (π / 2) π)
    (hm : R.IncidentSlope (sweepParam O a φ θ) m) :
    1 + sweepPriceRate R O a φ θ m + R.differentialGap (sweepParam O a φ θ) m (-cos θ) ≤
      R.U_star * ‖sweepVelocity O a φ θ‖ := by
  have hs := (C.differential hm (neg_cos_mem (Ico_subset_Icc_self hθ))).2.1
  rw [sweepPriceRate_add_gap_eq_inner R O a φ m ⟨(half_pos pi_pos).le.trans hθ.1, hθ.2.le⟩]
  exact (real_inner_le_norm _ _).trans_eq (by rw [norm_slope_frame _ hs])

theorem exists_rightDeriv_sweepPrice (h : Straddles O θ (sweepDir a φ θ)) :
    ∃ m, R.IncidentSlope (sweepParam O a φ θ) m ∧
      HasDerivWithinAt (sweepPrice R O a φ) (O.radius * sweepPriceRate R O a φ θ m) (Ici θ) θ := by
  obtain ⟨m, hm, hd⟩ := exists_rightDeriv_g_comp C (hasDerivAt_sweepParam h) h.param_mem
  refine ⟨m, hm, ((hasDerivAt_halfWidth O θ).hasDerivWithinAt.mul hd).congr_deriv ?_⟩
  simp only [Function.comp_apply, sweepPriceRate]
  ring

def sweepExcess (R : ODERootData) (O : Disk) (a φ θ : ℝ) : ℝ :=
  O.radius * θ + sweepPrice R O a φ θ - R.U_star * x (sweepVisit O a φ θ)

theorem sweepExcess_rightDeriv (hθ : θ ∈ Ico (π / 2) π) (h : Straddles O θ (sweepDir a φ θ)) :
    let F := sweepExcess R O a φ
    DifferentiableWithinAt ℝ F (Ici θ) θ ∧
      ∃ m, R.IncidentSlope (sweepParam O a φ θ) m ∧
        derivWithin F (Ici θ) θ ≤ -(O.radius * R.differentialGap (sweepParam O a φ θ) m (-cos θ)) := by
  obtain ⟨m, hm, hd⟩ := exists_rightDeriv_sweepPrice C h
  have hx := hasDerivAt_x_sweepVisit ⟨(half_pos pi_pos).trans_le hθ.1, hθ.2⟩ h
  have hF : HasDerivWithinAt (sweepExcess R O a φ)
      (O.radius * (1 + sweepPriceRate R O a φ θ m - R.U_star * ‖sweepVelocity O a φ θ‖))
      (Ici θ) θ := by
    have ht := (hasDerivAt_id' θ).const_mul O.radius
    refine ((ht.hasDerivWithinAt.add hd).sub (hx.const_mul R.U_star).hasDerivWithinAt).congr_deriv ?_
    ring
  refine ⟨hF.differentiableWithinAt, m, hm, ?_⟩
  rw [hF.derivWithin (uniqueDiffWithinAt_Ici _), ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [sweepPriceRate_add_gap_le C hθ hm])
    O.radius_pos.le

theorem sweepExcess_rightDeriv_nonpos {b : ℝ} (ha : π / 2 ≤ a)
    (hg : ∀ t ∈ Icc a b, Gate O t (sweepDir a φ t)) (hθ : θ ∈ Ico a b) :
    let F := sweepExcess R O a φ
    HasDerivWithinAt F (derivWithin F (Ici θ) θ) (Ici θ) θ ∧ derivWithin F (Ici θ) θ ≤ 0 := by
  have hb := (hg b ⟨hθ.1.trans hθ.2.le, le_rfl⟩).angle.2
  have hi : θ ∈ Ico (π / 2) π := ⟨ha.trans hθ.1, hθ.2.trans_le hb⟩
  have hs := (hg θ (Ico_subset_Icc_self hθ)).straddles ⟨(half_pos pi_pos).trans_le hi.1, hi.2⟩
  obtain ⟨hd, m, hm, hle⟩ := sweepExcess_rightDeriv C hi hs
  have hgap := C.differentialGap_nonneg hm (neg_cos_mem (Ico_subset_Icc_self hi))
  exact ⟨hd.hasDerivWithinAt, hle.trans (neg_nonpos.mpr (mul_nonneg O.radius_pos.le hgap))⟩

end DelaunayStretch.SignedCircleCosts
