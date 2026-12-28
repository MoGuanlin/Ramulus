module

public import DelaunayDirect.WeakPrice.Bridge.CorePlacement
public import DelaunayDirect.WeakPrice.Bridge.PolygonPrice
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ShortChords

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

namespace WeightedGraph

open Polygon

variable {V : Type} {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  (G : WeightedGraph V) (e : G.graph ≃g P.edgeGraph)
  (hw : ∀ ⦃x y⦄, G.graph.Adj x y → edgeWeight X s(e x, e y) = G.weight s(x, y))

include hw

theorem weight_symm_of_adj {u v : P.vertices} (huv : P.edgeGraph.Adj u v) :
    G.weight s(e.symm u, e.symm v) = edgeWeight X s(u, v) := by
  simpa only [RelIso.apply_symm_apply] using (hw (e.symm.map_adj_iff.mpr huv)).symm

theorem edgeAdmissible_iff (h : P.vertices → ℝ) :
    EdgeAdmissible X h ↔ G.Admissible (h ∘ e) := by
  constructor
  · intro hh x y hxy
    exact (hh (e.map_adj_iff.mpr hxy)).trans_eq (hw hxy)
  · intro hh u v huv
    have h' := (hh (e.symm.map_adj_iff.mpr huv)).trans_eq (G.weight_symm_of_adj e hw huv)
    simpa only [Function.comp_apply, RelIso.apply_symm_apply, edgeWeight_mk] using h'

theorem admissible_iff_edgeAdmissible (f : V → ℝ) :
    G.Admissible f ↔ EdgeAdmissible X (f ∘ e.symm) := by
  rw [G.edgeAdmissible_iff e hw]
  simp only [Function.comp_def, RelIso.symm_apply_apply]

theorem graphDist_eq_d_G [Fintype V] (x y : V) :
    graphDist X (e x) (e y) = G.d_G x y := by
  apply le_antisymm
  · apply graphDist_le_iff_labels.mpr
    intro h hh
    exact (abs_sub_le_iff.mp (G.le_d_G ((G.edgeAdmissible_iff e hw h).mp hh) x y)).2
  · apply G.d_G_le_iff_labels.mpr
    intro f hf
    have h := (G.admissible_iff_edgeAdmissible e hw f).mp hf
    simpa only [Function.comp_apply, RelIso.symm_apply_apply] using h.le_graphDist (e x) (e y)

end WeightedGraph

namespace Core

open Polygon

variable {b n : ℕ} (C : Core b n) (hn : 0 < n)

theorem polygon_adj_iff (u v : (C.polygon hn).vertices) :
    (C.polygon hn).edgeGraph.Adj u v ↔ C.graph.Adj u.val v.val :=
  edgeGraph_adj.trans (C.mem_polygon_edges_iff hn _)

@[simp] theorem polygonVertex_adj_iff (x y : Vertex n) :
    (C.polygon hn).edgeGraph.Adj (C.polygonVertex hn x) (C.polygonVertex hn y) ↔
      C.graph.Adj x y :=
  C.polygon_adj_iff hn _ _

def polygonGraphIso : C.graph ≃g (C.polygon hn).edgeGraph where
  toEquiv := C.polygonVertex hn
  map_rel_iff' := C.polygonVertex_adj_iff hn _ _

@[simp] theorem polygonGraphIso_apply (x : Vertex n) :
    C.polygonGraphIso hn x = C.polygonVertex hn x := rfl

@[simp] theorem polygonGraphIso_symm_apply (u : (C.polygon hn).vertices) :
    (C.polygonGraphIso hn).symm u = u.val := rfl

theorem polygon_edgeWeight {u v : (C.polygon hn).vertices}
    (he : (C.polygon hn).edgeGraph.Adj u v) :
    edgeWeight (C.polygonPlacement hn) s(u, v) = C.weight s(u.val, v.val) :=
  C.polygon_realizesLengths hn u v he

theorem polygonVertex_edgeWeight ⦃x y : Vertex n⦄ (he : C.graph.Adj x y) :
    edgeWeight (C.polygonPlacement hn) s(C.polygonVertex hn x, C.polygonVertex hn y) =
      C.weight s(x, y) :=
  C.polygon_edgeWeight hn ((C.polygonVertex_adj_iff hn x y).mpr he)

@[simp] theorem polygon_graphDist (x y : Vertex n) :
    graphDist (C.polygonPlacement hn) (C.polygonVertex hn x) (C.polygonVertex hn y) =
      C.d_G x y :=
  C.weighted.graphDist_eq_d_G (C.polygonGraphIso hn) (C.polygonVertex_edgeWeight hn) x y

abbrev polygonIntrinsicDist (x y : Vertex n) : ℝ :=
  intrinsicDist (C.polygonPlacement hn) ((C.polygon hn).vertex (C.polygonVertex hn x))
    ((C.polygon hn).vertex (C.polygonVertex hn y))

variable {U : ℝ} (h : Repair.PriceBounds U) (hatt : ∃ f, Repair.WeakReading f Repair.V_W)
include h hatt

theorem d_G_le_two_mul_of_polygonIntrinsicDist_le {x y : Vertex n} {D : ℝ}
    (hD : C.polygonIntrinsicDist hn x y ≤ D) : C.d_G x y ≤ 2 * D := by
  rw [← C.polygon_graphDist hn x y]
  exact h.graphDist_le_two_mul_of_intrinsicDist_le hatt (C.polygon_legalPlacement hn) hD

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
