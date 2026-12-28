module

public import DelaunayDirect.WeakPrice.Bridge.CappedStraightLift

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Polygon

variable {b n : ℕ} {D V : ℝ}

namespace Core

variable (C : Core b (n + 1)) {x y : C.CappedVertex} {p q : Vertex (n + 1)}

@[simp] theorem cappedPolygon_graphDist (x y : C.CappedVertex) :
    graphDist C.cappedPlacement (C.cappedPolygonVertex x) (C.cappedPolygonVertex y) =
      C.cappedGraph.d_G x y :=
  C.cappedGraph.graphDist_eq_d_G C.cappedPolygonGraphIso C.cappedPolygonVertex_edgeWeight x y

theorem score_of_cappedInteriorLift (h : C.CappedInteriorLift x y D) :
    score C.cappedPlacement (C.cappedPolygonVertex x) (C.cappedPolygonVertex y) =
      C.cappedGraph.d_G x y / D := by
  rw [score, C.cappedPolygon_graphDist, C.dist_cappedPlacement_of_cappedInteriorLift h]

theorem cappedScore_mem_scoreSet (h : C.CappedInteriorLift x y D) (hD : R b / 100 ≤ D) :
    C.cappedGraph.d_G x y / D ∈ scoreSet b := by
  rw [← C.score_of_cappedInteriorLift h]
  exact (C.isTest_of_cappedInteriorLift h hD).mem_scoreSet

end Core

theorem NoHigherScore.cappedScoreBound (hs : NoHigherScore b V) : Core.CappedScoreBound b V := by
  intro n C _ x y D h hD
  exact hs (C.cappedScore_mem_scoreSet h hD)

end DelaunayDirect.WeakPrice.UnitPolygon
