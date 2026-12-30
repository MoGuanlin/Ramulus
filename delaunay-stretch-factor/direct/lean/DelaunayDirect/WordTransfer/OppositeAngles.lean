module

public import DelaunayDirect.WordTransfer.SideOrder
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect.WordTransfer.QueryFrame.CrossedSide

open Real
open scoped InnerProductSpace EuclideanGeometry

variable {F : QueryFrame} (s : F.CrossedSide) {D : Pt}

theorem inner_opposite (D : Pt) :
    ⟪s.A - D, s.B - D⟫_ℝ = s.tangent D ^ 2 + s.normal D ^ 2 - s.x ^ 2 := by
  have h := norm_sub_sq_real (s.A - D) (s.B - D)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    ← s.two_mul_x, s.dist_sq, s.dist_sq, s.coords_A.1, s.coords_A.2,
    s.coords_B.1, s.coords_B.2] at h
  linear_combination h / 2

theorem abs_det_opposite (D : Pt) :
    |(s.tangent s.A - s.tangent D) * (s.normal s.B - s.normal D) -
      (s.normal s.A - s.normal D) * (s.tangent s.B - s.tangent D)| =
      2 * s.x * |s.normal D| := by
  rw [s.coords_A.1, s.coords_A.2, s.coords_B.1, s.coords_B.2,
    ← abs_of_pos (mul_pos zero_lt_two s.x_pos), ← abs_mul, ← abs_neg (2 * s.x * s.normal D)]
  congr 1
  ring

theorem sin_opposite_mul_dists (D : Pt) :
    sin (∠ s.A D s.B) * (dist s.A D * dist s.B D) = 2 * s.x * |s.normal D| := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (InnerProductGeometry.sin_angle_mul_norm_mul_norm (s.A - D) (s.B - D)).trans ?_
  rw [← s.abs_det_opposite, ← sqrt_sq_eq_abs, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, s.dist_sq, s.dist_sq,
    s.inner_opposite, s.coords_A.1, s.coords_A.2, s.coords_B.1, s.coords_B.2]
  congr 1
  ring

theorem opposite_angle_mem (hn : s.normal D ≠ 0) : ∠ s.A D s.B ∈ Set.Ioo 0 π := by
  have hs : 0 < sin (∠ s.A D s.B) * (dist s.A D * dist s.B D) := by
    rw [s.sin_opposite_mul_dists]
    exact mul_pos (mul_pos zero_lt_two s.x_pos) (abs_pos.mpr hn)
  have hp := pos_of_mul_pos_left hs (mul_nonneg dist_nonneg dist_nonneg)
  refine ⟨(EuclideanGeometry.angle_nonneg ..).lt_of_ne ?_,
    (EuclideanGeometry.angle_le_pi ..).lt_of_ne ?_⟩
  · intro he
    exact hp.ne (sin_zero.symm.trans (congrArg sin he))
  · intro he
    exact hp.ne' ((congrArg sin he).trans sin_pi)

namespace Incident

variable {s} {T : Triangle} (h : s.Incident T)

include h

theorem inner_of_vertex (hd : D ∈ T.vertices) :
    ⟪s.A - D, s.B - D⟫_ℝ = 2 * s.normal D * s.ξ T :=
  (s.inner_opposite D).trans (h.circle_eq (T.on_circle hd)).symm

theorem ξ_eq_signed_cot (hd : D ∈ T.vertices) (hn : s.normal D ≠ 0) :
    s.ξ T = s.x * Real.sign (s.normal D) * cot (∠ s.A D s.B) := by
  have hc : cos (∠ s.A D s.B) * (dist s.A D * dist s.B D) = 2 * s.normal D * s.ξ T := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (InnerProductGeometry.cos_angle_mul_norm_mul_norm _ _).trans (h.inner_of_vertex hd)
  have hcot : cot (∠ s.A D s.B) * (2 * s.x * |s.normal D|) = 2 * s.normal D * s.ξ T := by
    rw [← s.sin_opposite_mul_dists, ← mul_assoc, cot_eq_cos_div_sin,
      div_mul_cancel₀ _ (sin_pos_of_mem_Ioo (s.opposite_angle_mem hn)).ne', hc]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hn)
  rw [← hcot]
  rcases hn.lt_or_gt with hl | hr
  · rw [Real.sign_of_neg hl, abs_of_neg hl]
    ring
  · rw [Real.sign_of_pos hr, abs_of_pos hr]
    ring

theorem opposite_angle_left (hd : D ∈ T.vertices) (hn : s.normal D < 0) :
    ∠ s.A D s.B = s.t T := by
  apply strictAntiOn_cot.injOn (s.opposite_angle_mem hn.ne) h.angle.1
  apply mul_left_cancel₀ (neg_ne_zero.mpr s.x_pos.ne')
  simpa only [Real.sign_of_neg hn, mul_neg_one] using
    (h.ξ_eq_signed_cot hd hn.ne).symm.trans h.ξ_eq_neg_cot

theorem opposite_angle_right (hd : D ∈ T.vertices) (hn : 0 < s.normal D) :
    ∠ s.A D s.B = π - s.t T := by
  have ht : π - s.t T ∈ Set.Ioo 0 π :=
    ⟨sub_pos.mpr h.angle.1.2, sub_lt_self _ h.angle.1.1⟩
  apply strictAntiOn_cot.injOn (s.opposite_angle_mem hn.ne') ht
  apply mul_left_cancel₀ s.x_pos.ne'
  have hcot : cot (π - s.t T) = -cot (s.t T) := by
    rw [cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div, cot_eq_cos_div_sin]
  rw [hcot, mul_neg, ← neg_mul, ← h.ξ_eq_neg_cot]
  simpa only [Real.sign_of_pos hn, mul_one] using (h.ξ_eq_signed_cot hd hn.ne').symm

theorem x_eq_radius_mul_sin (hd : D ∈ T.vertices) (ha : D ≠ s.A) (hb : D ≠ s.B) :
    s.x = T.circumdisk.radius * sin (∠ s.A D s.B) := by
  rcases (h.normal_ne_zero_of_third hd ha hb).lt_or_gt with hl | hr
  · rw [h.opposite_angle_left hd hl, h.angle.2.2]
  · rw [h.opposite_angle_right hd hr, sin_pi_sub, h.angle.2.2]

omit h

variable {S : Finset Pt} {𝒟 : DelaunayTriangulation S} {L R : Triangle}
  (hL : s.Incident L) (hR : s.Incident R) {P Q : Pt}

include hL hR

theorem ξ_le_of_left_vertex (hl : L ∈ 𝒟.triangles) (hr : R ∈ 𝒟.triangles)
    (hp : P ∈ L.vertices) (hn : s.normal P < 0) : s.ξ L ≤ s.ξ R := by
  have hpow := 𝒟.power_nonneg hr (𝒟.vertices_subset L hl hp)
  rw [hR.power_on_circle hL (L.on_circle hp)] at hpow
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonneg_left hpow hn) zero_lt_two)

theorem opposite_angle_sum_le_iff (hp : P ∈ L.vertices) (hq : Q ∈ R.vertices)
    (hnp : s.normal P < 0) (hnq : 0 < s.normal Q) :
    ∠ s.A P s.B + ∠ s.A Q s.B ≤ π ↔ s.ξ L ≤ s.ξ R := by
  rw [hL.opposite_angle_left hp hnp, hR.opposite_angle_right hq hnq,
    ← le_sub_iff_add_le, sub_sub_cancel, hL.ξ_le_iff_t_le hR]

theorem opposite_angle_sum_le_pi (hl : L ∈ 𝒟.triangles) (hr : R ∈ 𝒟.triangles)
    (hp : P ∈ L.vertices) (hq : Q ∈ R.vertices)
    (hnp : s.normal P < 0) (hnq : 0 < s.normal Q) :
    ∠ s.A P s.B + ∠ s.A Q s.B ≤ π :=
  (hL.opposite_angle_sum_le_iff hR hp hq hnp hnq).mpr (hL.ξ_le_of_left_vertex hR hl hr hp hnp)

theorem opposite_angle_sum_eq_pi_iff (hp : P ∈ L.vertices) (hq : Q ∈ R.vertices)
    (hnp : s.normal P < 0) (hnq : 0 < s.normal Q) :
    ∠ s.A P s.B + ∠ s.A Q s.B = π ↔ P ∈ R.circumdisk.circle := by
  rw [hL.opposite_angle_left hp hnp, hR.opposite_angle_right hq hnq,
    ← eq_sub_iff_add_eq, sub_sub_cancel, ← hR.ξ_eq_iff_mem_circle hL (L.on_circle hp) hnp.ne,
    eq_comm, le_antisymm_iff, le_antisymm_iff, hL.ξ_le_iff_t_le hR, hR.ξ_le_iff_t_le hL]

theorem incidence_interval (hl : L ∈ 𝒟.triangles) (hr : R ∈ 𝒟.triangles)
    (hp : P ∈ L.vertices) (hq : Q ∈ R.vertices)
    (hnp : s.normal P < 0) (hnq : 0 < s.normal Q) :
    let I := Set.Icc (∠ s.A Q s.B) (π - ∠ s.A P s.B)
    I.Nonempty ∧ I ⊆ Set.Ioo 0 π := by
  have hsum := hL.opposite_angle_sum_le_pi hR hl hr hp hq hnp hnq
  exact ⟨Set.nonempty_Icc.mpr (le_sub_iff_add_le'.mpr hsum),
    Set.Icc_subset_Ioo (s.opposite_angle_mem hnq.ne').1
      (sub_lt_self _ (s.opposite_angle_mem hnp.ne).1)⟩

theorem incidence_interval_of_cocircular (hp : P ∈ L.vertices) (hq : Q ∈ R.vertices)
    (hnp : s.normal P < 0) (hnq : 0 < s.normal Q) (hc : P ∈ R.circumdisk.circle) :
    Set.Icc (∠ s.A Q s.B) (π - ∠ s.A P s.B) = {∠ s.A Q s.B} := by
  have he := (hL.opposite_angle_sum_eq_pi_iff hR hp hq hnp hnq).mpr hc
  rw [← he, add_sub_cancel_left, Set.Icc_self]

end Incident

end DelaunayDirect.WordTransfer.QueryFrame.CrossedSide
