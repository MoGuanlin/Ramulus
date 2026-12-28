module

public import DelaunayDirect.WeakPrice.Bridge.PolygonTriangleFaces

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Set SaturatedPrice

namespace Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {a c : P.faces} {r : P.dual.Walk a c}

theorem walkFace_castSucc (r : P.dual.Walk a c) (j : Fin r.darts.length) :
    walkFace r j.castSucc = (r.darts.get j).fst := by
  rw [List.get_eq_getElem, SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

theorem walkFace_succ (r : P.dual.Walk a c) (j : Fin r.darts.length) :
    walkFace r j.succ = (r.darts.get j).snd := by
  rw [List.get_eq_getElem, SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

theorem walkFace_mem_cutFaces_before (hr : r.IsPath) {j : Fin r.darts.length}
    {i : Fin (r.darts.length + 1)} (hi : i < j.succ) :
    walkFace r i ∈ cutFaces (r.darts.get j).fst (r.darts.get j).snd := by
  obtain ⟨k, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  · rw [walkFace_castSucc]
    refine (mem_cutFaces_or (r.darts.get j).adj _).resolve_right fun hm => ?_
    have hsub := (strictAnti_cutFaces hr).antitone (Fin.castSucc_lt_succ_iff.mp hi)
    exact Finset.disjoint_left.mp (disjoint_cutFaces (r.darts.get k).adj)
      (self_mem_cutFaces _ _) (hsub hm)
  · exact (not_lt_of_ge (Fin.le_last _) hi).elim

theorem walkFace_mem_cutFaces_after (hr : r.IsPath) {j : Fin r.darts.length}
    {i : Fin (r.darts.length + 1)} (hi : j.succ ≤ i) :
    walkFace r i ∈ cutFaces (r.darts.get j).snd (r.darts.get j).fst := by
  cases i using Fin.cases with
  | zero => exact (not_le_of_gt j.succ_pos hi).elim
  | succ k =>
    rw [walkFace_succ]
    exact (strictAnti_cutFaces hr).antitone (Fin.succ_le_succ_iff.mp hi) (self_mem_cutFaces _ _)

theorem mem_crossingEdge_iff (hr : r.IsPath) (j : Fin r.darts.length) {x : ι} :
    x ∈ crossingEdge r j ↔ (∃ i < j.succ, x ∈ (walkFace r i).val) ∧
      ∃ k ≥ j.succ, x ∈ (walkFace r k).val := by
  rw [← Sym2.mem_toFinset]
  constructor
  · intro hx
    have he : (walkFace r j.castSucc).val ∩ (walkFace r j.succ).val =
        (crossingEdge r j).toFinset := by
      rw [walkFace_castSucc, walkFace_succ]
      exact shared_vertices_of_dual_adj (r.darts.get j).adj
    rw [← he, Finset.mem_inter] at hx
    exact ⟨⟨_, j.castSucc_lt_succ, hx.1⟩, ⟨_, le_rfl, hx.2⟩⟩
  · rintro ⟨⟨i, hi, hxi⟩, ⟨k, hk, hxk⟩⟩
    exact inter_subset_hinge_of_mem_cutFaces (r.darts.get j).adj
      (walkFace_mem_cutFaces_before hr hi) (walkFace_mem_cutFaces_after hr hk)
      (Finset.mem_inter.mpr ⟨hxi, hxk⟩)

theorem CrossingOrders.entry_tip_fresh {j : Fin r.darts.length} (o : CrossingOrders r j)
    (hr : r.IsPath) :
    faceVertex (walkFace r j.succ) (o.entryOrder 2) ∉
      ⋃ i < j.succ, range (faceVertex (walkFace r i)) := by
  intro hm
  obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.mp hm
  exact o.entry_tip_notMem ((mem_crossingEdge_iff hr j).mpr
    ⟨⟨i, hi, mem_range_faceVertex.mp hmem⟩, ⟨_, le_rfl, faceVertex_mem _ _⟩⟩)

def faceSlot (f : P.faces) (v : P.vertices) (hv : v.val ∈ f.val) : Fin 3 :=
  (faceNumbering f).symm ⟨v.val, hv⟩

@[simp] theorem faceVertex_faceSlot (f : P.faces) (v : P.vertices) (hv : v.val ∈ f.val) :
    faceVertex f (faceSlot f v hv) = v :=
  Subtype.ext (congrArg (Subtype.val : f.val → ι)
    ((faceNumbering f).apply_symm_apply ⟨v.val, hv⟩))

namespace IsTest

variable {b : ℕ} {p q : P.vertices} {γ : Path (P.vertex p) (P.vertex q)}
  (h : IsTest b X p q) (hne : ¬ P.edgeGraph.Adj p q)
  (hγ : IsStraightLift X γ) (hi : MapsTo γ (Ioo 0 1) P.interiorRegion) (hr : TraversesFaces γ r)

def trianglePath :
    TrianglePath ((developedGraph X).point p) ((developedGraph X).point q) r.darts.length where
  ne := h.developed_ne
  face i := faceTriangle h.placement.nondegenerate (walkFace r i)
  start := faceSlot a p (vertex_mem_simplex.mp hr.endpoints.1)
  finish := faceSlot c q (vertex_mem_simplex.mp hr.endpoints.2)
  source := by rw [faceTriangle_points, walkFace_zero, faceVertex_faceSlot]
  target := by rw [faceTriangle_points, walkFace_last, faceVertex_faceSlot]
  exitOrder j := (crossingOrders r j).exitOrder
  entryOrder j := (crossingOrders r j).entryOrder
  shared j := (crossingOrders r j).shared_points h.placement.nondegenerate
  u := crossingMark r γ
  ordered := hr.strictMono_crossingMark
  crossing j := h.transverseCrossing hne hγ hi hr j (crossingOrders r j).edge

theorem trianglePath_legal : (h.trianglePath hne hγ hi hr).Legal :=
  fun j => (crossingOrders r j).hingeAngle_add_le_pi h.placement.toLegalPlacement

def trianglePathInGraph :
    (h.trianglePath hne hγ hi hr).InGraph (developedGraph X) p q where
  index i := faceVertex (walkFace r i)
  compatible j := (crossingOrders r j).shared
  point _ _ := rfl
  edge i _ _ := faceVertex_adj (walkFace r i)
  start := by simp only [trianglePath, walkFace_zero, faceVertex_faceSlot]
  finish := by simp only [trianglePath, walkFace_last, faceVertex_faceSlot]

theorem trianglePathInGraph_fresh : (h.trianglePathInGraph hne hγ hi hr).Fresh :=
  fun j => (crossingOrders r j).entry_tip_fresh hr.isPath

include h

theorem straightLiftCases_of_not_adj (hne : ¬ P.edgeGraph.Adj p q) :
    (developedGraph X).StraightLiftCases p q := by
  obtain ⟨γ, hγ, hi, a, c, r, hr, _⟩ := h.exists_traversal_of_not_adj hne
  exact Or.inr ⟨_, h.trianglePath hne hγ hi hr, h.trianglePathInGraph hne hγ hi hr,
    h.trianglePath_legal hne hγ hi hr, h.trianglePathInGraph_fresh hne hγ hi hr⟩

end IsTest

end Polygon

theorem hasScoreLifts (b : ℕ) : HasScoreLifts b (scoreSet b) :=
  hasScoreLifts_of_nonadjacent fun h hne => h.straightLiftCases_of_not_adj hne

end DelaunayDirect.WeakPrice.UnitPolygon
