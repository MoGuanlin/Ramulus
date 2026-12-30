module

public import DelaunayDirect.WeakPrice.Bridge.CappedTravelDistance

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

namespace Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {u v : P.vertices}

theorem IsStraightLift.cast {x y x' y' : P.vertices → ℝ} {γ : Path x y}
    (h : IsStraightLift X γ) (hx : x' = x) (hy : y' = y) :
    IsStraightLift X (γ.cast hx hy) := by
  subst x' y'
  exact h

namespace IsMinimizingPath

variable {γ : Path (P.vertex u) (P.vertex v)}
  (h : IsMinimizingPath X γ) (hX : P.Nondegenerate X)

theorem image_arcPath_Ioo_of_interior
    (hi : Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion) :
    h.arcPath hX '' Set.Ioo (h.arcTime 0) (h.arcTime 1) = γ '' Set.Ioo 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, rfl⟩ := h.surjective_arcTime s
    exact ⟨t, ⟨h.monotone_arcTime.reflect_lt hs.1, h.monotone_arcTime.reflect_lt hs.2⟩,
      (h.arcPath_arcTime hX t).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hv := notMem_range_vertex_of_mem_interiorRegion (hi ht)
    refine ⟨h.arcTime t, ⟨(h.monotone_arcTime ht.1.le).lt_of_ne ?_,
      (h.monotone_arcTime ht.2.le).lt_of_ne ?_⟩, h.arcPath_arcTime hX t⟩
    · exact fun he => hv ⟨u, γ.source.symm.trans ((h.arcTime_eq_iff hX).mp he)⟩
    · exact fun he => hv ⟨v, γ.target.symm.trans ((h.arcTime_eq_iff hX).mp he.symm)⟩

theorem disjoint_vertexTimes_of_interior
    (hi : Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion) :
    Disjoint (Set.Ioo (h.arcTime 0) (h.arcTime 1)) (h.vertexTimes hX) := by
  refine Set.disjoint_left.mpr fun s hs => ?_
  have hm := Set.mem_image_of_mem (h.arcPath hX) hs
  rw [h.image_arcPath_Ioo_of_interior hX hi] at hm
  exact notMem_range_vertex_of_mem_interiorRegion (hi.image_subset hm)

include h hX in
theorem exists_straightLift_of_interior (ho : P.OppositeTips X) (huv : u ≠ v)
    (hi : Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion) :
    ∃ η : Path (P.vertex u) (P.vertex v), IsStraightLift X η ∧
      η '' Set.Ioo 0 1 = γ '' Set.Ioo 0 1 := by
  have hlt : h.arcTime 0 < h.arcTime 1 := by
    refine (h.monotone_arcTime zero_le_one).lt_of_ne fun he => ?_
    have he' := (h.arcTime_eq_iff hX).mp he
    rw [γ.source, γ.target] at he'
    exact huv (P.vertex_injective he')
  have hs := h.isStraightLift_arcSubpath hX ho hlt.le (h.disjoint_vertexTimes_of_interior hX hi)
  have ha := (h.arcPath_arcTime hX 0).trans γ.source
  have hb := (h.arcPath_arcTime hX 1).trans γ.target
  refine ⟨_, hs.cast ha.symm hb.symm, ?_⟩
  rw [Path.cast_coe, h.image_arcSubpath_Ioo hX hlt, h.image_arcPath_Ioo_of_interior hX hi]

end IsMinimizingPath

theorem exists_interiorStraightLift_iff (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (huv : u ≠ v) :
    (∃ γ : Path (P.vertex u) (P.vertex v), IsStraightLift X γ ∧
      Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion) ↔
    ∃ γ : Path (P.vertex u) (P.vertex v), IsMinimizingPath X γ ∧
      Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion := by
  constructor
  · rintro ⟨γ, hγ, hi⟩
    exact ⟨γ, hγ.isMinimizingPath, hi⟩
  · rintro ⟨γ, hγ, hi⟩
    obtain ⟨η, hη, he⟩ := hγ.exists_straightLift_of_interior hX ho huv hi
    exact ⟨η, hη, Set.mapsTo_iff_image_subset.mpr (he.subset.trans hi.image_subset)⟩

end Polygon

namespace Core

open Polygon

variable {b n : ℕ} (C : Core b (n + 1)) {x y : C.CappedVertex} {D : ℝ}

theorem exists_straightLift_of_cappedInteriorLift (h : C.CappedInteriorLift x y D) :
    ∃ γ : Path (C.cappedPolygon.vertex (C.cappedPolygonVertex x))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex y)),
      IsStraightLift C.cappedPlacement γ ∧
      Set.MapsTo γ (Set.Ioo 0 1) C.cappedPolygon.interiorRegion :=
  (exists_interiorStraightLift_iff C.cappedPolygon_legalPlacement.nondegenerate
    C.cappedPolygon_legalPlacement.opposite (C.cappedPolygonVertex.injective.ne h.1)).mpr
      (C.exists_minimizingPath_of_cappedInteriorLift h)

theorem dist_cappedPlacement_of_cappedInteriorLift (h : C.CappedInteriorLift x y D) :
    dist (C.cappedPlacement (C.cappedPolygonVertex x))
      (C.cappedPlacement (C.cappedPolygonVertex y)) = D := by
  obtain ⟨_, hγ, _⟩ := C.exists_straightLift_of_cappedInteriorLift h
  rw [← hγ.intrinsicDist_vertices, ← C.cappedDistance_eq_intrinsicDist, h.2.1]

theorem isTest_of_cappedInteriorLift (h : C.CappedInteriorLift x y D) (hD : R b / 100 ≤ D) :
    IsTest b C.cappedPlacement (C.cappedPolygonVertex x) (C.cappedPolygonVertex y) :=
  ⟨C.cappedPolygon_testPlacement, hD.trans_eq (C.dist_cappedPlacement_of_cappedInteriorLift h).symm,
    C.exists_straightLift_of_cappedInteriorLift h⟩

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
