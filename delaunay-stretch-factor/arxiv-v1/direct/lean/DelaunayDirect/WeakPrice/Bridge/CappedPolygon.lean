module

public import DelaunayDirect.WeakPrice.Bridge.CoreEndAngles

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

variable {b n : ℕ} (C : Core b (n + 1))

theorem initialFanPolygon_vertices : C.initialFanPolygon.vertices = Finset.univ :=
  C.initialBase.fanPolygon_vertices_eq_univ C.initialBase_mem_polygon_boundary
    (C.polygon_vertices (Nat.succ_pos n))

theorem initialFanPolygon_edges :
    (C.initialFanPolygon.edges : Set (Sym2 _)) = C.initialBase.attach.graph.edgeSet :=
  C.initialBase.fanPolygon_edges C.initialBase_mem_polygon_boundary
    (C.polygon_edges (Nat.succ_pos n))

abbrev cappedPolygon : Polygon C.CappedVertex :=
  C.finalBase.fanPolygon C.finalBase_mem_fanPolygon_boundary

theorem cappedPolygon_vertices : C.cappedPolygon.vertices = Finset.univ :=
  C.finalBase.fanPolygon_vertices_eq_univ C.finalBase_mem_fanPolygon_boundary
    C.initialFanPolygon_vertices

theorem card_cappedPolygon_vertices_lt : C.cappedPolygon.vertices.card < vertexLimit b := by
  rw [cappedPolygon_vertices, Finset.card_univ]
  exact C.card_cappedVertex_lt

theorem mem_cappedPolygon_edges_iff (e : Sym2 C.CappedVertex) :
    e ∈ C.cappedPolygon.edges ↔ e ∈ C.cappedGraph.graph.edgeSet :=
  C.finalBase.mem_fanPolygon_edges_iff C.finalBase_mem_fanPolygon_boundary
    C.initialFanPolygon_edges e

theorem cappedPolygon_adj_iff (u v : C.cappedPolygon.vertices) :
    C.cappedPolygon.edgeGraph.Adj u v ↔ C.cappedGraph.graph.Adj u.val v.val :=
  C.mem_cappedPolygon_edges_iff _

def cappedPolygonVertex : C.CappedVertex ≃ C.cappedPolygon.vertices :=
  C.finalBase.fanPolygonVertex C.finalBase_mem_fanPolygon_boundary C.initialFanPolygon_vertices

@[simp] theorem cappedPolygonVertex_val (x : C.CappedVertex) :
    (C.cappedPolygonVertex x).val = x := rfl

@[simp] theorem cappedPolygonVertex_adj_iff (x y : C.CappedVertex) :
    C.cappedPolygon.edgeGraph.Adj (C.cappedPolygonVertex x) (C.cappedPolygonVertex y) ↔
      C.cappedGraph.graph.Adj x y :=
  C.cappedPolygon_adj_iff _ _

def cappedPolygonGraphIso : C.cappedGraph.graph ≃g C.cappedPolygon.edgeGraph :=
  C.finalBase.fanPolygonGraphIso C.finalBase_mem_fanPolygon_boundary
    C.initialFanPolygon_vertices C.initialFanPolygon_edges

@[simp] theorem cappedPolygonGraphIso_apply (x : C.CappedVertex) :
    C.cappedPolygonGraphIso x = C.cappedPolygonVertex x := rfl

@[simp] theorem cappedPolygonGraphIso_symm_apply (u : C.cappedPolygon.vertices) :
    C.cappedPolygonGraphIso.symm u = u.val := rfl

def initialFanPlacement : C.initialFanPolygon.vertices → Point :=
  C.existsUnique_initialFan_legal_extension.exists.choose

theorem initialFanPolygon_realizesLengths :
    C.initialFanPolygon.RealizesLengths C.initialBase.attach.weight C.initialFanPlacement :=
  C.existsUnique_initialFan_legal_extension.exists.choose_spec.1

theorem initialFanPolygon_legalPlacement : C.initialFanPolygon.LegalPlacement C.initialFanPlacement :=
  C.existsUnique_initialFan_legal_extension.exists.choose_spec.2.1

@[simp] theorem initialFanPlacement_fanOldVertex (v : (C.polygon (Nat.succ_pos n)).vertices) :
    C.initialFanPlacement (C.initialBase.fanOldVertex C.initialBase_mem_polygon_boundary v) =
      C.polygonPlacement (Nat.succ_pos n) v :=
  C.existsUnique_initialFan_legal_extension.exists.choose_spec.2.2.1 v

theorem initialFanPlacement_finalBase_oppositeAngleLE :
    C.initialFanPolygon.OppositeAngleLE C.initialFanPlacement s(C.finalBase.u, C.finalBase.v)
      C.finalCap.β :=
  C.existsUnique_initialFan_legal_extension.exists.choose_spec.2.2.2

theorem existsUnique_finalFan_legal_extension :
    ∃! X : C.cappedPolygon.vertices → Point,
      C.cappedPolygon.RealizesLengths C.cappedGraph.weight X ∧
      C.cappedPolygon.LegalPlacement X ∧
      ∀ v, X (C.finalBase.fanOldVertex C.finalBase_mem_fanPolygon_boundary v) =
        C.initialFanPlacement v :=
  C.finalBase.existsUnique_fanPolygon_legal_extension C.finalBase_mem_fanPolygon_boundary
    C.initialFanPolygon_realizesLengths C.initialFanPolygon_legalPlacement
    C.initialFanPlacement_finalBase_oppositeAngleLE

def cappedPlacement : C.cappedPolygon.vertices → Point :=
  C.existsUnique_finalFan_legal_extension.exists.choose

theorem cappedPolygon_realizesLengths :
    C.cappedPolygon.RealizesLengths C.cappedGraph.weight C.cappedPlacement :=
  C.existsUnique_finalFan_legal_extension.exists.choose_spec.1

theorem cappedPolygon_legalPlacement : C.cappedPolygon.LegalPlacement C.cappedPlacement :=
  C.existsUnique_finalFan_legal_extension.exists.choose_spec.2.1

@[simp] theorem cappedPlacement_fanOldVertex (v : C.initialFanPolygon.vertices) :
    C.cappedPlacement (C.finalBase.fanOldVertex C.finalBase_mem_fanPolygon_boundary v) =
      C.initialFanPlacement v :=
  C.existsUnique_finalFan_legal_extension.exists.choose_spec.2.2 v

theorem cappedPolygon_edgeWeight {u v : C.cappedPolygon.vertices}
    (he : C.cappedPolygon.edgeGraph.Adj u v) :
    Polygon.edgeWeight C.cappedPlacement s(u, v) = C.cappedGraph.weight s(u.val, v.val) :=
  C.cappedPolygon_realizesLengths u v he

theorem cappedPolygonVertex_edgeWeight ⦃x y : C.CappedVertex⦄ (he : C.cappedGraph.graph.Adj x y) :
    Polygon.edgeWeight C.cappedPlacement s(C.cappedPolygonVertex x, C.cappedPolygonVertex y) =
      C.cappedGraph.weight s(x, y) :=
  C.cappedPolygon_edgeWeight ((C.cappedPolygonVertex_adj_iff x y).mpr he)

end DelaunayDirect.WeakPrice.UnitPolygon.Core
