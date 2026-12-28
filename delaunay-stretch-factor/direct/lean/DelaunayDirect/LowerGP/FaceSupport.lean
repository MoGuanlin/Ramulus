module

public import DelaunayDirect.LowerGP.ConvexLift
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.LeftRight

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set Filter Topology
open AffineMap (lineMap)

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S}
    {i j : Fin D.faces.length} {G : Face D.Vertex} {x y : Point}

def equalityRegion (D : RhombusSort S) (i : Fin D.faces.length) : Set Point :=
  {x ∈ boundaryHull D.site D.boundary | D.hullLift x = ((D.faces.get i).map D.site).heightPlane x}

namespace Sorted

variable {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem heightPlane_slope_le_hullLift_sub
    (hx : x ∈ interior ((D.faces.get i).map D.site).hull)
    (hy : y ∈ boundaryHull D.site D.boundary) :
    ((D.faces.get i).map D.site).heightPlane.contLinear (y - x) ≤ D.hullLift y - D.hullLift x := by
  have h₀ := AffineMap.lineMap_apply_zero (k := ℝ) x y
  have hnear := (AffineMap.lineMap_continuous.tendsto' _ _ h₀).eventually_mem
    (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t, ht, hm, ht'⟩ := (hnear.and (eventually_lt_nhds zero_lt_one)).exists_gt
  have hx' := H.face_hull_subset_boundaryHull (D.faces.get_mem i) (interior_subset hx)
  have hs := H.hullLift_slope_mono hx' hy le_rfl ht le_rfl ht'.le zero_lt_one le_rfl
  have hm₀ : lineMap x y (0 : ℝ) ∈ ((D.faces.get i).map D.site).hull :=
    h₀.symm ▸ interior_subset hx
  rwa [H.hullLift_slope_of_mem_face ht.ne hm₀ hm, h₀, AffineMap.lineMap_apply_one,
    sub_zero, div_one] at hs

theorem heightPlane_le_hullLift (i : Fin D.faces.length) (hy : y ∈ boundaryHull D.site D.boundary) :
    ((D.faces.get i).map D.site).heightPlane y ≤ D.hullLift y := by
  obtain ⟨x, hx⟩ := (H.built.ok.1 _ (D.faces.get_mem i)).1.interior_hull_nonempty
  have hs := H.heightPlane_slope_le_hullLift_sub hx hy
  rwa [← vsub_eq_sub y x, ContinuousAffineMap.contLinear_apply_vsub, vsub_eq_sub,
    H.hullLift_eqOn_face i (interior_subset hx), sub_le_sub_iff_right] at hs

theorem heightPlane_le_on_face (i : Fin D.faces.length)
    (hy : y ∈ ((D.faces.get j).map D.site).hull) :
    ((D.faces.get i).map D.site).heightPlane y ≤ ((D.faces.get j).map D.site).heightPlane y :=
  (H.heightPlane_le_hullLift i (H.face_hull_subset_boundaryHull (D.faces.get_mem j) hy)).trans_eq
    (H.hullLift_eqOn_face j hy)

theorem heightPlane_le_norm_sq_site (i : Fin D.faces.length) (u : D.Vertex) :
    ((D.faces.get i).map D.site).heightPlane (D.site u).point ≤ ‖(D.site u).point‖ ^ 2 :=
  (H.heightPlane_le_hullLift i (H.site_mem_boundaryHull u)).trans_eq (H.hullLift_site u)

theorem heightPlane_le_norm_sq (i : Fin D.faces.length) (hx : x ∈ D.sitePoints) :
    ((D.faces.get i).map D.site).heightPlane x ≤ ‖x‖ ^ 2 := by
  rw [← Finset.mem_coe, coe_sitePoints] at hx
  obtain ⟨u, rfl⟩ := hx
  exact H.heightPlane_le_norm_sq_site i u

theorem faceSide_heightPlane_le_norm_sq (hg : G ∈ D.faceSides) (hx : x ∈ D.sitePoints) :
    (G.map D.site).heightPlane x ≤ ‖x‖ ^ 2 := by
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
  rw [H.built.heightPlane_eq_of_mem_sides hi]
  exact H.heightPlane_le_norm_sq i hx

theorem hullLift_isGreatest (hx : x ∈ boundaryHull D.site D.boundary) :
    IsGreatest (Set.range fun i : Fin D.faces.length =>
      ((D.faces.get i).map D.site).heightPlane x) (D.hullLift x) := by
  obtain ⟨i, hi⟩ := H.mem_boundaryHull_iff_exists_face_index.mp hx
  refine ⟨⟨i, (H.hullLift_eqOn_face i hi).symm⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact H.heightPlane_le_hullLift j hx

theorem hullLift_le_iff (hx : x ∈ boundaryHull D.site D.boundary) {r : ℝ} :
    D.hullLift x ≤ r ↔ ∀ i : Fin D.faces.length, ((D.faces.get i).map D.site).heightPlane x ≤ r := by
  rw [isLUB_le_iff (H.hullLift_isGreatest hx).isLUB, mem_upperBounds, Set.forall_mem_range]

theorem face_hull_subset_equalityRegion (i : Fin D.faces.length) :
    ((D.faces.get i).map D.site).hull ⊆ D.equalityRegion i :=
  fun _ hx => ⟨H.face_hull_subset_boundaryHull (D.faces.get_mem i) hx, H.hullLift_eqOn_face i hx⟩

theorem site_mem_equalityRegion_iff (i : Fin D.faces.length) (u : D.Vertex) :
    (D.site u).point ∈ D.equalityRegion i ↔
      ((D.faces.get i).map D.site).heightPlane (D.site u).point = ‖(D.site u).point‖ ^ 2 := by
  rw [equalityRegion, mem_ofPred_eq, and_iff_right (H.site_mem_boundaryHull u), H.hullLift_site,
    eq_comm]

theorem mem_equalityRegion_iff (hx : x ∈ boundaryHull D.site D.boundary) :
    x ∈ D.equalityRegion i ↔ ∀ j : Fin D.faces.length,
      ((D.faces.get j).map D.site).heightPlane x ≤ ((D.faces.get i).map D.site).heightPlane x := by
  rw [equalityRegion, mem_ofPred_eq, and_iff_right hx, ← H.hullLift_le_iff hx]
  exact ⟨Eq.le, fun hle => hle.antisymm (H.heightPlane_le_hullLift i hx)⟩

theorem convex_equalityRegion (i : Fin D.faces.length) : Convex ℝ (D.equalityRegion i) := by
  apply convex_iff_segment_subset.mpr
  rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  have hm := (convex_boundaryHull ..).lineMap_mem hx hy ht
  refine ⟨hm, le_antisymm ?_ (H.heightPlane_le_hullLift i hm)⟩
  rw [Face.heightPlane_lineMap, ← ex, ← ey]
  exact H.hullLift_lineMap_le hx hy ht

theorem mem_equalityRegion_iff_of_mem_face_interior
    (hx : x ∈ interior ((D.faces.get j).map D.site).hull) :
    x ∈ D.equalityRegion i ↔
      ((D.faces.get i).map D.site).heightPlane = ((D.faces.get j).map D.site).heightPlane := by
  constructor
  · intro hi
    have he := hi.2.symm.trans (H.hullLift_eqOn_face j (interior_subset hx))
    ext y
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, t * ((D.faces.get i).map D.site).heightPlane y ≤
        t * ((D.faces.get j).map D.site).heightPlane y := by
      have h₀ := AffineMap.lineMap_apply_zero (k := ℝ) x y
      filter_upwards [(AffineMap.lineMap_continuous.tendsto' _ _ h₀).eventually_mem
        (mem_interior_iff_mem_nhds.mp hx)] with t ht
      have hle := H.heightPlane_le_on_face i ht
      rwa [Face.heightPlane_lineMap, Face.heightPlane_lineMap, he, add_le_add_iff_left] at hle
    obtain ⟨t, ht, hle⟩ := hnear.exists_gt
    obtain ⟨s, hs, hge⟩ := hnear.exists_lt
    exact (le_of_mul_le_mul_left hle ht).antisymm
      (le_of_not_gt fun hlt => (mul_lt_mul_of_neg_left hlt hs).not_ge hge)
  · intro he
    rw [equalityRegion, he]
    exact H.face_hull_subset_equalityRegion j (interior_subset hx)

theorem equalityRegion_eq_iff (i j : Fin D.faces.length) :
    D.equalityRegion i = D.equalityRegion j ↔
      ((D.faces.get i).map D.site).heightPlane = ((D.faces.get j).map D.site).heightPlane := by
  constructor
  · intro he
    obtain ⟨x, hx⟩ := (H.built.ok.1 _ (D.faces.get_mem j)).1.interior_hull_nonempty
    rw [← H.mem_equalityRegion_iff_of_mem_face_interior hx, he]
    exact H.face_hull_subset_equalityRegion j (interior_subset hx)
  · intro he
    rw [equalityRegion, equalityRegion, he]

theorem hinge_equalityRegion_eq_iff {J : Hinge D.Vertex} (hJ : J ∈ D.hinges)
    (hij : D.HingeBetween i j J) :
    D.equalityRegion i = D.equalityRegion j ↔ J.angleSum D.site = Real.pi :=
  (H.equalityRegion_eq_iff i j).trans (H.built.hinge_heightPlane_eq_iff hJ hij)

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
