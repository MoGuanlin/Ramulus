import DelaunayChains.IntegerCoordinates.FaceHeights

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

local instance : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩

theorem edgeDet_coordinates (a b c : Pt) :
    edgeDet a b c = (x b - x a) * (y c - y a) - (x c - x a) * (y b - y a) := by
  rw [edgeDet_apply, ← map_sub]
  change planeOrientation.areaForm (b - a) (c - a) = _
  rw [planeOrientation.areaForm_to_volumeForm, planeOrientation.volumeForm_robust
    (EuclideanSpace.basisFun (Fin 2) ℝ) rfl, Module.Basis.det_apply, Matrix.det_fin_two]
  rfl

theorem edgeDet_swap_right (a b c : Pt) : edgeDet a c b = -edgeDet a b c := by
  rw [edgeDet_apply, edgeDet_apply, ← map_sub, ← map_sub]
  exact planeOrientation.areaForm_swap _ _

theorem edgeDet_cyclic (a b c : Pt) : edgeDet a b c = edgeDet b c a := by
  rw [edgeDet_swap b a, neg_apply, edgeDet_swap_right b c a, neg_neg]

variable {X : Finset Pt} {u v : X} {c : Pt}

def CCWStep (u v : X) : Prop :=
  BoundaryStep X u.val v.val ∧ Supports X v.val (edgeForm v.val u.val)

theorem CCWStep.det_pos (h : CCWStep u v)
    (hc : c ∈ interior (convexHull ℝ (X : Set Pt))) : 0 < edgeDet u.val v.val c := by
  rw [edgeDet_swap, neg_apply, neg_pos, edgeDet_apply, sub_neg]
  exact h.2.lt_of_interior hc

variable (DX : DelaunayTriangulation X)
include DX

theorem ccwStep_iff (hc : c ∈ interior (convexHull ℝ (X : Set Pt))) :
    CCWStep u v ↔ BoundaryStep X u.val v.val ∧ 0 < edgeDet u.val v.val c := by
  refine ⟨fun h => ⟨h.1, h.det_pos hc⟩, fun ⟨h, hp⟩ => ⟨h, ?_⟩⟩
  rw [edgeDet_swap, neg_apply, neg_pos, edgeDet_apply, sub_neg] at hp
  have hn := edgeForm_ne_zero h.symm.ne
  have he := edgeForm_eq v.val u.val
  have hvu : DX.graph.Adj v u := boundaryGraph_le DX h.symm
  refine (not_meetsSide_iff hn).mp fun hm => ?_
  have hneg : MeetsSide (-edgeForm v.val u.val) v.val (convexHull ℝ (X : Set Pt)) :=
    ⟨c, interior_subset hc, neg_lt_neg hp⟩
  obtain ⟨T, ⟨ht, hpos⟩, _⟩ := existsUnique_edgeFace_onSide DX hvu he hm
  obtain ⟨U, ⟨hu, hneg⟩, _⟩ := existsUnique_edgeFace_onSide DX hvu (congrArg Neg.neg he) hneg
  have heq := (card_eq_one_iff_existsUnique.mp
    (card_edgeFaces_of_boundary DX (mem_boundaryEdges.mpr h.symm))).unique hu ht
  exact (edgeFace_meetsSide_iff DX ht hn he).mp hpos (heq ▸ hneg)

theorem CCWStep.not_reverse (h : CCWStep u v) : ¬ CCWStep v u := by
  obtain ⟨c, hc⟩ := hull_interior_nonempty DX
  intro hr
  have hp := hr.det_pos hc
  rw [edgeDet_swap, neg_apply, neg_pos] at hp
  exact (h.det_pos hc).not_gt hp

theorem existsUnique_ccwSteps (hu : u.val ∈ hullSites X) :
    (∃! v, CCWStep u v) ∧ (∃! v, CCWStep v u) := by
  obtain ⟨c, hc⟩ := hull_interior_nonempty DX
  obtain ⟨f, hf⟩ := exists_support DX (mem_hullSites.mp hu).2
  have hg := edgeForm_ne_zero (ne_of_apply_ne f (hf.lt_of_interior hc).ne')
  have he := edgeForm_eq u.val c
  constructor
  · refine (existsUnique_congr fun v : X => ?_).mpr
      (existsUnique_boundaryStep_onSide hf hc (neg_ne_zero.mpr hg) (congrArg Neg.neg he))
    rw [ccwStep_iff DX hc, edgeDet_swap_right, neg_pos, edgeDet_apply, sub_neg,
      neg_apply, neg_apply, neg_lt_neg_iff]
  refine (existsUnique_congr fun v : X => ?_).mpr (existsUnique_boundaryStep_onSide hf hc hg he)
  rw [ccwStep_iff DX hc, edgeDet_cyclic, edgeDet_apply, sub_pos]
  exact and_congr_left' ⟨BoundaryStep.symm, BoundaryStep.symm⟩

end DelaunayChains.IntegerCoordinates
