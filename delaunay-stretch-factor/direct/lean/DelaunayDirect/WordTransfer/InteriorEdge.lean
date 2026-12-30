module

public import DelaunayDirect.WordTransfer.OppositeAngles
import Mathlib.Tactic.Linarith

@[expose] public section

namespace DelaunayDirect.WordTransfer

open AffineMap Real
open scoped EuclideanGeometry

namespace QueryFrame.CrossedSide.Incident

variable {F : QueryFrame} {s : F.CrossedSide} {T L R : Triangle} {D P Q X Y : Pt}
  (h : s.Incident T)

include h

theorem mem_vertices_iff_of_third (hd : D ∈ T.vertices) (ha : D ≠ s.A) (hb : D ≠ s.B) :
    X ∈ T.vertices ↔ X = s.A ∨ X = s.B ∨ X = D := by
  classical
  have he : ({s.A, s.B, D} : Finset Pt) = T.vertices := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, h.upper, h.lower, hd]
    · rw [T.card_vertices, Finset.card_eq_three.mpr
        ⟨s.A, s.B, D, s.straddles.ne, ha.symm, hb.symm, rfl⟩]
  rw [← he, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

private theorem exists_on_bisector (hd : D ∈ T.vertices) :
    ∃ X ∈ T.region, s.tangent X = 0 ∧ ∃ r > 0, s.normal X = r * s.normal D := by
  have endpoint : ∃ E ∈ T.vertices, s.normal E = 0 ∧ s.tangent E ≠ 0 ∧
      Wbtw ℝ (s.tangent E) 0 (s.tangent D) := by
    rcases le_total 0 (s.tangent D) with hpos | hneg
    · refine ⟨s.B, h.lower, s.coords_B.2, ?_, ?_⟩
      · rw [s.coords_B.1]
        exact neg_ne_zero.mpr s.x_pos.ne'
      · rw [s.coords_B.1]
        exact .of_le_of_le (neg_nonpos.mpr s.x_pos.le) hpos
    · refine ⟨s.A, h.upper, s.coords_A.2, s.coords_A.1.trans_ne s.x_pos.ne', ?_⟩
      rw [s.coords_A.1]
      exact (Wbtw.of_le_of_le hneg s.x_pos.le).symm
  obtain ⟨E, he, hn, ht, r, hr, hz⟩ := endpoint
  have hpos : 0 < r := hr.1.lt_of_ne fun heq => ht (by simpa [← heq] using hz)
  refine ⟨lineMap E D r, (convex_convexHull ℝ _).lineMap_mem (T.vertex_mem_region he)
    (T.vertex_mem_region hd) hr, ?_, r, hpos, ?_⟩
  · rwa [apply_lineMap]
  · rw [apply_lineMap, lineMap_apply_ring, hn, mul_zero, zero_add]

private theorem mem_of_normal_between (hy : Y ∈ T.region)
    (htx : s.tangent X = 0) (hty : s.tangent Y = 0)
    (hb : Wbtw ℝ 0 (s.normal X) (s.normal Y)) : X ∈ T.region := by
  obtain ⟨r, hr, he⟩ := hb
  have hw : s.W ∈ T.region := (convex_convexHull ℝ _).midpoint_mem
    (T.vertex_mem_region h.upper) (T.vertex_mem_region h.lower)
  have htw : s.tangent s.W = 0 := by simp [tangent_apply]
  have hnw : s.normal s.W = 0 := by simp [normal_apply]
  have eq : lineMap s.W Y r = X := by
    rw [← dist_eq_zero, ← sq_eq_zero_iff, s.dist_sq, apply_lineMap, apply_lineMap,
      htw, hty, htx, hnw, he]
    simp
  rw [← eq]
  exact (convex_convexHull ℝ _).lineMap_mem hw hy hr

omit h

private theorem signs_of_order {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * p ≤ b * q) (hx : ¬Wbtw ℝ 0 (a * p) (b * q)) (hy : ¬Wbtw ℝ 0 (b * q) (a * p)) :
    p < 0 ∧ 0 < q :=
  ⟨lt_of_not_ge fun hn => hx (.of_le_of_le (mul_nonneg ha.le hn) hab),
    lt_of_not_ge fun hn => hy (Wbtw.of_le_of_le hab (mul_nonpos_of_nonneg_of_nonpos hb.le hn)).symm⟩

variable {S : Finset Pt} {𝒟 : DelaunayTriangulation S} (hL : s.Incident L) (hR : s.Incident R)

include hL hR

theorem opposite_normals (hl : L ∈ 𝒟.triangles) (hr : R ∈ 𝒟.triangles)
    (hp : P ∈ L.vertices) (hq : Q ∈ R.vertices)
    (hpa : P ≠ s.A) (hpb : P ≠ s.B) (hqa : Q ≠ s.A) (hqb : Q ≠ s.B) (hne : P ≠ Q) :
    (s.normal P < 0 ∧ 0 < s.normal Q) ∨ (s.normal Q < 0 ∧ 0 < s.normal P) := by
  have common : L.region ∩ R.region ⊆ s.normal ⁻¹' {0} := by
    rw [𝒟.common_face L hl R hr]
    apply convexHull_min _ ((convex_singleton _).affine_preimage s.normal)
    rintro Z ⟨hzl, hzr⟩
    rcases (hL.mem_vertices_iff_of_third hp hpa hpb).mp hzl with rfl | rfl | rfl
    · exact s.coords_A.2
    · exact s.coords_B.2
    · have hz := (hR.mem_vertices_iff_of_third hq hqa hqb).mp hzr
      exact (hne ((hz.resolve_left hpa).resolve_left hpb)).elim
  obtain ⟨X, hx, htx, a, ha, hnx⟩ := hL.exists_on_bisector hp
  obtain ⟨Y, hy, hty, b, hb, hny⟩ := hR.exists_on_bisector hq
  have nx : s.normal X ≠ 0 :=
    hnx.trans_ne (mul_ne_zero ha.ne' (hL.normal_ne_zero_of_third hp hpa hpb))
  have ny : s.normal Y ≠ 0 :=
    hny.trans_ne (mul_ne_zero hb.ne' (hR.normal_ne_zero_of_third hq hqa hqb))
  have hx' (hbt : Wbtw ℝ 0 (s.normal X) (s.normal Y)) : False :=
    nx (common ⟨hx, hR.mem_of_normal_between hy htx hty hbt⟩)
  have hy' (hbt : Wbtw ℝ 0 (s.normal Y) (s.normal X)) : False :=
    ny (common ⟨hL.mem_of_normal_between hx hty htx hbt, hy⟩)
  rw [hnx, hny] at hx' hy'
  rcases le_total (a * s.normal P) (b * s.normal Q) with hab | hba
  · exact Or.inl (signs_of_order ha hb hab hx' hy')
  · exact Or.inr (signs_of_order hb ha hba hy' hx')

end QueryFrame.CrossedSide.Incident

variable {A B P Q : Pt} {T L R : Triangle}

theorem exists_straddles (hab : A ≠ B) : ∃ F : QueryFrame, F.Straddles A B := by
  let W := midpoint ℝ A B
  let V : Pt := W + !₂[y A - y B, x B - x A]
  have hx : x V - x W = y A - y B := by simp [V, x]
  have hy : y V - y W = x B - x A := by simp [V, y]
  have hd : dist W V = dist A B := by
    rw [dist_comm, ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_coordinates, hx, hy,
      dist_sq_coordinates, sub_sq_comm (x B) (x A), add_comm]
  have hp := dist_pos.mpr hab
  let F : QueryFrame := ⟨W, V, dist_pos.mp (hd.symm ▸ hp)⟩
  have gap : F.Y A - F.Y B = dist A B := by
    rw [QueryFrame.Y, QueryFrame.along_sub]
    change -((y V - y W) / dist W V) * (x A - x B) +
      (x V - x W) / dist W V * (y A - y B) = _
    rw [hx, hy, hd, ← neg_div, neg_sub, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      ← sq, ← sq, ← dist_sq_coordinates, sq, mul_div_cancel_right₀ _ hp.ne']
  have mid := F.Y_midpoint A B
  rw [show midpoint ℝ A B = F.u from rfl, F.Y_u] at mid
  exact ⟨F, by constructor <;> linarith only [gap, mid, hp]⟩

theorem side_length_eq_two_mul_radius_mul_sin
    (ha : A ∈ T.vertices) (hb : B ∈ T.vertices) (hp : P ∈ T.vertices)
    (hab : A ≠ B) (hpa : P ≠ A) (hpb : P ≠ B) :
    dist A B = 2 * T.circumdisk.radius * sin (∠ A P B) := by
  obtain ⟨F, hf⟩ := exists_straddles hab
  let s : F.CrossedSide := ⟨A, B, hf⟩
  have h : s.Incident T := ⟨ha, hb⟩
  rw [mul_assoc]
  exact s.two_mul_x.symm.trans (congrArg (2 * ·) (h.x_eq_radius_mul_sin hp hpa hpb))

theorem opposite_angles_of_shared_edge {S : Finset Pt} {𝒟 : DelaunayTriangulation S}
    (hl : L ∈ 𝒟.triangles) (hr : R ∈ 𝒟.triangles) (hab : A ≠ B)
    (hla : A ∈ L.vertices) (hlb : B ∈ L.vertices) (hra : A ∈ R.vertices) (hrb : B ∈ R.vertices)
    (hp : P ∈ L.vertices) (hp' : P ∉ R.vertices) (hq : Q ∈ R.vertices) (hq' : Q ∉ L.vertices) :
    ∠ A P B + ∠ A Q B ≤ π ∧ (∠ A P B + ∠ A Q B = π ↔ P ∈ R.circumdisk.circle) := by
  obtain ⟨F, hf⟩ := exists_straddles hab
  let s : F.CrossedSide := ⟨A, B, hf⟩
  have hL : s.Incident L := ⟨hla, hlb⟩
  have hR : s.Incident R := ⟨hra, hrb⟩
  rcases hL.opposite_normals hR hl hr hp hq (ne_of_mem_of_not_mem hra hp').symm
    (ne_of_mem_of_not_mem hrb hp').symm (ne_of_mem_of_not_mem hla hq').symm
    (ne_of_mem_of_not_mem hlb hq').symm (ne_of_mem_of_not_mem hp hq') with
    ⟨hnp, hnq⟩ | ⟨hnq, hnp⟩
  · exact ⟨hL.opposite_angle_sum_le_pi hR hl hr hp hq hnp hnq,
      hL.opposite_angle_sum_eq_pi_iff hR hp hq hnp hnq⟩
  · rw [add_comm]
    refine ⟨hR.opposite_angle_sum_le_pi hL hr hl hq hp hnq hnp,
      (hR.opposite_angle_sum_eq_pi_iff hL hq hp hnq hnp).trans ?_⟩
    rw [← hL.ξ_eq_iff_mem_circle hR (R.on_circle hq) hnq.ne,
      ← hR.ξ_eq_iff_mem_circle hL (L.on_circle hp) hnp.ne', eq_comm]

end DelaunayDirect.WordTransfer
