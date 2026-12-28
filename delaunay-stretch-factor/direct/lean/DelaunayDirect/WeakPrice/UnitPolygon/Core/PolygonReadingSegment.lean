module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonReadingCuts
public import DelaunayDirect.EdgeReading.PolarSegment
public import DelaunayDirect.EdgeReading.Normalize
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open EdgeReading Real Set
open scoped EuclideanSpace NNReal

variable {T : NormalizedFace} (S : PolarSegment T)

theorem polar_mem_ball_iff {r θ : ℝ} (hr : 0 ≤ r) :
    polar r θ ∈ Metric.ball (polar (1 / 2) (π / 2)) (1 / 2) ↔ r ∈ Ioo 0 (sin θ) := by
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num), dist_polar_sq,
    cos_sub, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_add, mul_one]
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  rw [mem_Ioo, and_iff_right h]
  refine Iff.trans ?_ (mul_lt_mul_iff_right₀ h)
  constructor <;> intro he <;> linarith only [he]

theorem polarSegment_r_mem_Ioo (hp : S.p < sin T.α) (hq : S.q < sin T.γ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : S.r x ∈ Ioo 0 (sin (S.θ x)) := by
  apply (polar_mem_ball_iff (S.r_pos hx).le).mp
  rw [S.polar_eq hx]
  exact (convex_ball _ _).lineMap_mem
    ((polar_mem_ball_iff S.hp.1.le).mpr ⟨S.hp.1, hp⟩)
    ((polar_mem_ball_iff S.hq.1.le).mpr ⟨S.hq.1, hq⟩) hx

namespace IsReconstructedReading

variable {P₀ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : IsReconstructedReading P₀ f)

include hf

variable (hP : 0 ≤ P₀)

include hP

theorem radial_sub_le_of_polarSegment (hp : S.p < sin T.α) (hq : S.q < sin T.γ) :
    T.radial (angleProfile f) S.q T.γ - T.radial (angleProfile f) S.p T.α ≤
      P₀ * dist S.X S.Y := by
  rw [← S.r_one, ← S.θ_one, ← S.r_zero, ← S.θ_zero]
  exact hf.radial_sub_le_of_speed_le hP (r' := S.r') (θ' := S.θ')
    S.continuousOn_r S.continuousOn_θ S.mapsTo_sector
    (fun _ hx => polarSegment_r_mem_Ioo S hp hq (Ico_subset_Icc_self hx))
    (fun _ hx => (S.hasDerivAt_r (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun _ hx => (S.hasDerivAt_θ (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun _ hx => (S.θ'_pos (Ico_subset_Icc_self hx)).le)
    (fun _ hx => (S.speed (Ico_subset_Icc_self hx)).le)

theorem radialComparison (T : NormalizedFace) : T.RadialComparison (angleProfile f) P₀ := by
  refine T.radialComparison_of_interior (hf.continuousOn_radial T) ?_
  intro p q hp hq
  let S : PolarSegment T := ⟨p, q, Ioo_subset_Ioc_self hp, Ioo_subset_Ioc_self hq⟩
  exact hf.radial_sub_le_of_polarSegment S hP hp.2 hq.2

theorem sideComparison : SideComparison (angleProfile f) P₀ :=
  sideComparison_of_radial (hf.radialComparison hP)

end IsReconstructedReading

end DelaunayDirect.WeakPrice.UnitPolygon
