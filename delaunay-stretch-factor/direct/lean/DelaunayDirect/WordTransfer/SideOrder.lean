module

public import DelaunayDirect.WordTransfer.SideParameters
import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect.WordTransfer.QueryFrame

open Real

theorem strictAntiOn_cot : StrictAntiOn cot (Set.Ioo 0 π) := by
  intro a ha b hb hab
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    div_lt_div_iff₀ (sin_pos_of_mem_Ioo hb) (sin_pos_of_mem_Ioo ha),
    ← sub_pos, mul_comm (cos a), ← sin_sub]
  exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) ((sub_lt_self _ ha.1).trans hb.2)

namespace CrossedSide

variable {F : QueryFrame} {P Q : Pt} {L R : Triangle}

theorem exists_vertex_normal_pos (s : F.CrossedSide) (hp : Wbtw ℝ s.A P s.B)
    (hq : Q ∈ R.region) (hy : F.Y P = F.Y Q) (hx : F.X P < F.X Q) :
    ∃ D ∈ R.vertices, 0 < s.normal D := by
  have h := s.normal_lt hy hx
  rw [s.normal_eq_zero hp] at h
  by_contra hn
  have hsub : (R.vertices : Set Pt) ⊆ s.normal ⁻¹' Set.Iic 0 :=
    fun D hd => le_of_not_gt fun hpos => hn ⟨D, hd, hpos⟩
  exact h.not_ge (convexHull_min hsub ((convex_Iic _).affine_preimage s.normal) hq)

namespace Incident

variable {s : F.CrossedSide} (hL : s.Incident L) (hR : s.Incident R)
  {S : Finset Pt} {𝒟 : DelaunayTriangulation S} {D : Pt}

theorem normal_ne_zero_of_third {T : Triangle} (h : s.Incident T)
    (hd : D ∈ T.vertices) (ha : D ≠ s.A) (hb : D ≠ s.B) : s.normal D ≠ 0 := by
  intro hn
  have he := h.circle_eq (T.on_circle hd)
  rw [hn, mul_zero, zero_mul, zero_pow (by decide), add_zero, eq_comm,
    sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at he
  have unique {P : Pt} (ht : s.tangent D = s.tangent P) (hp : s.normal P = 0) : D = P := by
    rw [← dist_eq_zero, ← sq_eq_zero_iff, s.dist_sq, ht, hn, hp]
    simp
  rcases he with he | he
  · exact ha (unique (he.trans s.coords_A.1.symm) s.coords_A.2)
  · exact hb (unique (he.trans s.coords_B.1.symm) s.coords_B.2)

include hL hR

theorem power_on_circle (hd : D ∈ R.circumdisk.circle) :
    L.circumdisk.power D = 2 * (s.ξ R - s.ξ L) * s.normal D := by
  rw [hL.power_eq, ← hR.circle_eq hd]
  ring

theorem ξ_le_of_vertex (hl : L ∈ 𝒟.triangles) (hr : R ∈ 𝒟.triangles)
    (hd : D ∈ R.vertices) (hn : 0 < s.normal D) : s.ξ L ≤ s.ξ R := by
  have h := 𝒟.power_nonneg hl (𝒟.vertices_subset R hr hd)
  rwa [hL.power_on_circle hR (R.on_circle hd), mul_nonneg_iff_of_pos_right hn,
    mul_nonneg_iff_of_pos_left zero_lt_two, sub_nonneg] at h

theorem ξ_le_of_section (hl : L ∈ 𝒟.triangles) (hr : R ∈ 𝒟.triangles)
    (hp : Wbtw ℝ s.A P s.B) (hq : Q ∈ R.region)
    (hy : F.Y P = F.Y Q) (hx : F.X P < F.X Q) : s.ξ L ≤ s.ξ R := by
  obtain ⟨D, hd, hn⟩ := s.exists_vertex_normal_pos hp hq hy hx
  exact hL.ξ_le_of_vertex hR hl hr hd hn

theorem ξ_eq_iff_mem_circle (hd : D ∈ R.circumdisk.circle) (hn : s.normal D ≠ 0) :
    s.ξ L = s.ξ R ↔ D ∈ L.circumdisk.circle := by
  rw [← L.circumdisk.power_eq_zero_iff, hL.power_on_circle hR hd,
    mul_eq_zero_iff_right hn, mul_eq_zero_iff_left two_ne_zero, sub_eq_zero, eq_comm]

theorem ξ_eq_iff_center_eq :
    s.ξ L = s.ξ R ↔ L.circumdisk.center = R.circumdisk.center :=
  ⟨fun h => by rw [hL.center_eq, hR.center_eq, h], congrArg s.normal⟩

theorem ξ_le_iff_t_le : s.ξ L ≤ s.ξ R ↔ s.t L ≤ s.t R := by
  rw [hL.ξ_eq_neg_cot, hR.ξ_eq_neg_cot, neg_mul, neg_mul, neg_le_neg_iff,
    mul_le_mul_iff_of_pos_left s.x_pos, strictAntiOn_cot.le_iff_ge hR.angle.1 hL.angle.1]

end Incident

end CrossedSide

end DelaunayDirect.WordTransfer.QueryFrame
