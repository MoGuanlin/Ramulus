module

public import DelaunayDirect.LowerGP.CircleLift
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Extreme

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology
open AffineMap (lineMap)

theorem affine_le_of_convexOn_of_eqOn {C s : Set Point} {f : Point → ℝ} {g : Point →ᵃ[ℝ] ℝ}
    (hf : ConvexOn ℝ C f) (hs : s ⊆ C) (hi : (interior s).Nonempty) (he : EqOn f g s)
    {y : Point} (hy : y ∈ C) : g y ≤ f y := by
  obtain ⟨z, hz⟩ := hi
  have hg : ConcaveOn ℝ C g :=
    ⟨hf.1, fun _ _ _ _ _ _ _ _ hab => (Convex.combo_affine_apply hab).ge⟩
  have hzero : ∀ p ∈ s, (f - ⇑g) p = 0 := fun _ hp => sub_eq_zero.mpr (he hp)
  have hz₀ := hzero z (interior_subset hz)
  have hl : IsLocalMinOn (f - ⇑g) C z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)] with p hp
    exact hz₀.le.trans (hzero p hp).ge
  have hm := IsMinOn.of_isLocalMinOn_of_convexOn (hs (interior_subset hz)) hl (hf.sub hg)
  exact sub_nonneg.mp (hz₀.ge.trans (isMinOn_iff.mp hm y hy))

namespace RhombusSort

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S}
    {i j : Fin D.faces.length} {x : D.Vertex → Point} {u : D.Vertex} {y z : Point}

theorem CircleOrder.disjoint_openSegment_circleVertices (P : D.CircleOrder i x)
    (hy : y ∈ D.circleHull i x) (hz : z ∈ D.circleHull i x) (hne : y ≠ z) :
    Disjoint (openSegment ℝ y z) (x '' D.circleVertices i) := by
  rw [← P.extremePoints]
  refine Set.disjoint_left.mpr fun p hp he => ?_
  obtain ⟨ey, ez⟩ := (mem_extremePoints.mp he).2 y hy z hz hp
  exact hne (ey.trans ez.symm)

namespace Sorted

variable {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w) (P : D.CircleOrder i x)
    (Q : D.StrictPlacement (D.withPoints x))

include H P Q

theorem convexOn_circleLift_lineMap (hy : y ∈ D.circleHull i x) (hz : z ∈ D.circleHull i x) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (D.circleLift i x ∘ lineMap y z) := by
  rcases eq_or_ne y z with rfl | hne
  · rw [AffineMap.lineMap_same]
    exact convexOn_const (D.circleLift i x y) (convex_Icc ..)
  have hc : Convex ℝ (D.circleHull i x) := convex_convexHull ℝ _
  have hoff := P.disjoint_openSegment_circleVertices hy hz hne
  apply convexOn_Icc_of_local_affine_lower ((H.continuousOn_circleLift P).comp
    AffineMap.lineMap_continuous.continuousOn (hc.mapsTo_lineMap hy hz))
  exact fun t ht => H.circleLift_lineMap_local_lower P Q hy hz ht
    (Set.disjoint_left.mp hoff (lineMap_mem_openSegment ℝ y z ht))

theorem convexOn_circleLift : ConvexOn ℝ (D.circleHull i x) (D.circleLift i x) := by
  refine ⟨convex_convexHull ℝ _, ?_⟩
  intro y hy z hz a b ha hb hab
  simpa only [Function.comp_apply, Convex.combo_affine_apply hab,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    (H.convexOn_circleLift_lineMap P Q hy hz).2 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) ha hb hab

theorem movedFace_heightPlane_le_circleLift (hj : j ∈ D.equalityFaces i)
    (hy : y ∈ D.circleHull i x) :
    (D.movedFace x j).heightPlane y ≤ D.circleLift i x y :=
  affine_le_of_convexOn_of_eqOn (g := (D.movedFace x j).heightPlane.toAffineMap)
    (H.convexOn_circleLift P Q) (H.moved_face_hull_subset_circleHull x hj)
    (H.movedFace_clockwise P hj).interior_hull_nonempty (H.circleLift_eqOn_movedFace P hj) hy

theorem exists_higher_adjacent_movedFace (hj : j ∈ D.equalityFaces i)
    (hy : y ∈ D.circleHull i x) (hout : y ∉ (D.movedFace x j).hull) :
    ∃ k ∈ D.equalityFaces i, (∃ J ∈ D.hinges, D.HingeBetween j k J) ∧
      (D.movedFace x j).heightPlane y < (D.movedFace x k).heightPlane y := by
  obtain ⟨G, hg, hl⟩ := Face.exists_left_side_of_notMem_hull (H.movedFace_clockwise P hj) hout
  have hn : ¬ D.CircleSupport i x G := fun hs => (hs.hull_support hy).1.not_gt hl
  obtain ⟨k, hk, _, A, ha, hp, _⟩ := (H.circle_side_cases P hj hg).resolve_left hn
  refine ⟨k, hk, ?_, (Q.movedFace_heightPlane_lt_iff hg ha hp).mpr hl⟩
  rcases hp with hga | hag
  · exact ⟨⟨G, A⟩, hga, .inl ⟨hg, ha⟩⟩
  · exact ⟨⟨A, G⟩, hag, .inr ⟨ha, hg⟩⟩

theorem movedFace_heightPlane_lt_circleLift_iff (hj : j ∈ D.equalityFaces i)
    (hy : y ∈ D.circleHull i x) :
    (D.movedFace x j).heightPlane y < D.circleLift i x y ↔ y ∉ (D.movedFace x j).hull := by
  refine ⟨fun hlt hm => hlt.ne' (H.circleLift_eqOn_movedFace P hj hm), fun hout => ?_⟩
  obtain ⟨k, hk, _, hlt⟩ := H.exists_higher_adjacent_movedFace P Q hj hy hout
  exact hlt.trans_le (H.movedFace_heightPlane_le_circleLift P Q hk hy)

theorem movedFace_heightPlane_lt_norm_sq_of_mem_circleVertices (hj : j ∈ D.equalityFaces i)
    (hu : u ∈ D.circleVertices i) (hne : u ∉ D.faceVertices j) :
    (D.movedFace x j).heightPlane (x u) < ‖x u‖ ^ 2 := by
  have hy : x u ∈ D.circleHull i x := subset_convexHull ℝ _ (mem_image_of_mem x hu)
  rw [← H.circleLift_vertex P hu, H.movedFace_heightPlane_lt_circleLift_iff P Q hj hy,
    H.vertex_mem_movedFace_hull_iff P hj hu]
  exact hne

theorem movedFace_circumcircle_radius_lt_dist_of_mem_circleVertices (hj : j ∈ D.equalityFaces i)
    (hu : u ∈ D.circleVertices i) (hne : u ∉ D.faceVertices j) :
    (D.movedFace x j).circumcircle.radius < dist (x u) (D.movedFace x j).circumcenter :=
  ((D.movedFace x j).circumcircle_radius_lt_dist_iff _).mpr
    (H.movedFace_heightPlane_lt_norm_sq_of_mem_circleVertices P Q hj hu hne)

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
