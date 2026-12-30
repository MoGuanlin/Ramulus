module

public import DelaunayDirect.GPMotion.BoundaryRays
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry Filter Topology
open scoped Classical Real CoordinatePlane

variable {S : Finset Pt} {D : DelaunayTriangulation S} {i u v : S} {r z : Pt}

theorem FanReference.eventually_vertexAngleSum_of_boundaryRays (hr : FanReference D i r)
    (he : -r ∉ ⋃ T ∈ vertexTriangles D i, vertexSector T i)
    (hu : u ∈ boundaryRays D i 1) (hv : v ∈ boundaryRays D i (-1)) :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), vertexAngleSum D i p =
      fanArg r (p v - p i) - fanArg r (p u - p i) := by
  have h₁ := boundaryRays_eq_singleton hu
  have h₂ := boundaryRays_eq_singleton hv
  simp only [boundaryRays, neg_neg] at h₁ h₂
  filter_upwards [hr.eventually_vertexAngleSum_of_exterior he] with p hp
  rw [hp, ← Finset.sum_sdiff_sub_sum_sdiff, h₂, h₁, Finset.sum_singleton, Finset.sum_singleton]

private theorem eq_angle_of_boundaryRays (hu : u ∈ boundaryRays D i 1)
    (hv : v ∈ boundaryRays D i (-1)) {a : ℝ} (ha : 0 ≤ a) (hlt : a < 2 * π)
    (he : (a : Real.Angle) = ∡ u.val i.val v.val) : a = ∠ u.val i.val v.val := by
  have h₁ := Subtype.val_injective.ne (adj_of_mem_boundaryRays hu).ne.symm
  have h₂ := Subtype.val_injective.ne (adj_of_mem_boundaryRays hv).ne.symm
  rw [angle_eq_abs_oangle_toReal h₁ h₂, ← he, eq_comm, Real.Angle.abs_toReal_coe_eq_self_iff]
  refine ⟨ha, le_of_not_gt fun hp => ?_⟩
  have hn : (∡ u.val i.val v.val).sign = -1 := by
    rw [← he, ← Real.Angle.toReal_neg_iff_sign_neg,
      Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨hp, by linarith [Real.pi_pos]⟩]
    exact sub_neg.mpr hlt
  have hs := oangle_sign_of_mem_boundaryRays hu (subset_convexHull ℝ _ v.property)
  rw [hn] at hs
  exact absurd hs (by decide)

theorem vertexAngleSum_eq_angle_of_boundaryRays (hu : u ∈ boundaryRays D i 1)
    (hv : v ∈ boundaryRays D i (-1)) :
    vertexAngleSum D i Subtype.val = ∠ u.val i.val v.val := by
  obtain ⟨r, hr, he⟩ := exists_exterior_fanReference D (notMem_interior_of_mem_boundaryRays hu)
  have h := (hr.eventually_vertexAngleSum_of_boundaryRays he hu hv).self_of_nhds
  refine eq_angle_of_boundaryRays hu hv (vertexAngleSum_pos D i).le ?_ ?_
  · rw [h, fanArg, fanArg]
    linarith [(o.oangle r (u.val - i.val)).neg_pi_lt_toReal,
      (o.oangle r (v.val - i.val)).toReal_le_pi]
  · rw [h, fanArg, fanArg, Real.Angle.coe_sub, Real.Angle.coe_toReal, Real.Angle.coe_toReal]
    exact o.oangle_sub_left hr.ne_zero (sub_ne_zero.mpr
      (Subtype.val_injective.ne (adj_of_mem_boundaryRays hu).ne.symm)) (sub_ne_zero.mpr
      (Subtype.val_injective.ne (adj_of_mem_boundaryRays hv).ne.symm))

theorem vertexAngleSum_eq_pi_iff_of_boundary (D : DelaunayTriangulation S)
    (hi : i.val ∉ interior (convexHull ℝ (S : Set Pt))) :
    vertexAngleSum D i Subtype.val = π ↔
      ∃ x ∈ convexHull ℝ (S : Set Pt), ∃ y ∈ convexHull ℝ (S : Set Pt), Sbtw ℝ x i.val y := by
  obtain ⟨u, hu⟩ := nonempty_boundaryRays D hi (one_ne_zero : (1 : SignType) ≠ 0)
  obtain ⟨v, hv⟩ := nonempty_boundaryRays D hi (by decide : (-1 : SignType) ≠ 0)
  have ha := vertexAngleSum_eq_angle_of_boundaryRays hu hv
  rw [ha]
  constructor
  · exact fun he => ⟨_, subset_convexHull ℝ _ u.property, _, subset_convexHull ℝ _ v.property,
      angle_eq_pi_iff_sbtw.mp he⟩
  rintro ⟨x, hx, y, hy, hxy⟩
  have hl {s : SignType} {j : S} (hj : j ∈ boundaryRays D i s) :
      j.val ∈ line[ℝ, i.val, y] := by
    have hzero : (∡ j.val i.val y).sign = 0 := by
      rcases oangle_sign_of_mem_boundaryRays hj hy with h | h
      · exact h
      have hn := oangle_sign_of_mem_boundaryRays hj hx
      rw [hxy.oangle_eq_add_pi_right (Subtype.val_injective.ne (adj_of_mem_boundaryRays hj).ne.symm),
        Real.Angle.sign_add_pi, h, SignType.neg_eq_zero_iff, SignType.neg_eq_self_iff] at hn
      exact h.trans (hn.elim id id)
    exact (oangle_sign_eq_zero_iff_collinear.mp hzero).mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hxy.ne_right
  have hc := collinear_triple_of_mem_affineSpan_pair (hl hu)
    (left_mem_affineSpan_pair ℝ i.val y) (hl hv)
  rcases oangle_eq_zero_or_eq_pi_iff_collinear.mpr hc with hz | hp
  · have he := (oangle_eq_zero_iff_angle_eq_zero
      (Subtype.val_injective.ne (adj_of_mem_boundaryRays hu).ne.symm)
      (Subtype.val_injective.ne (adj_of_mem_boundaryRays hv).ne.symm)).mp hz
    exact ((vertexAngleSum_pos D i).ne' (ha.trans he)).elim
  · exact oangle_eq_pi_iff_angle_eq_pi.mp hp

theorem vertexAngleSum_eq_add_of_boundaryRays (hu : u ∈ boundaryRays D i 1)
    (hv : v ∈ boundaryRays D i (-1)) (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) :
    vertexAngleSum D i Subtype.val = ∠ u.val i.val z + ∠ z i.val v.val := by
  have h₁ := oangle_sign_of_boundaryRay_interior hu hz
  have h₂ : (∡ z i.val v.val).sign = 1 := by
    rw [← oangle_swap₁₃_sign, oangle_sign_of_boundaryRay_interior hv hz, neg_neg]
  have hlt {a b c : Pt} (h : (∡ a b c).sign = 1) : ∠ a b c < π :=
    angle_lt_pi_of_not_collinear (mt oangle_sign_eq_zero_iff_collinear.mpr (h.trans_ne one_ne_zero))
  rw [vertexAngleSum_eq_angle_of_boundaryRays hu hv]
  symm
  refine eq_angle_of_boundaryRays hu hv (add_nonneg (angle_nonneg _ _ _) (angle_nonneg _ _ _)) ?_ ?_
  · rw [two_mul]
    exact add_lt_add (hlt h₁) (hlt h₂)
  · rw [Real.Angle.coe_add, ← oangle_eq_angle_of_sign_eq_one h₁, ← oangle_eq_angle_of_sign_eq_one h₂]
    exact oangle_add (left_ne_of_oangle_sign_eq_one h₁) (right_ne_of_oangle_sign_eq_one h₁)
      (right_ne_of_oangle_sign_eq_one h₂)

end DelaunayDirect.GPMotion
