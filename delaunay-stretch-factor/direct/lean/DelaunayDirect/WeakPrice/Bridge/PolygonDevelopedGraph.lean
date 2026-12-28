module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonTests
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryScoreSupremum
public import DelaunayDirect.Geometry.TerminalNormalization

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open SaturatedPrice Geometry.TerminalNormalization

theorem cast_polygonScale (b : ℕ) : (polygonScale b : ℝ) = R b := by
  rw [polygonScale, Nat.mul_comm 10 b, Nat.cast_pow, Nat.cast_ofNat, R_eq_pow]

theorem polygonScale_pow_nine (b : ℕ) : polygonScale b ^ 9 = vertexLimit b := by
  rw [polygonScale, Nat.mul_comm 10 b, vertexLimit]

namespace Polygon

open scoped EuclideanGeometry unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {p q : P.vertices} {b : ℕ}

def developedGraph (X : P.vertices → Point) : DevelopedGraph P.vertices where
  graph := P.edgeGraph
  point v := ofComplex.symm (X v)
  connected := P.edgeGraph_connected

theorem developedGraph_point_eq_iff :
    (developedGraph X).point p = (developedGraph X).point q ↔ X p = X q :=
  ofComplex.symm.injective.eq_iff

theorem developedGraph_dist (X : P.vertices → Point) (p q : P.vertices) :
    dist ((developedGraph X).point p) ((developedGraph X).point q) = dist (X p) (X q) :=
  ofComplex.symm.dist_map _ _

theorem developedGraph_angle (X : P.vertices → Point) (u v w : P.vertices) :
    ∠ ((developedGraph X).point u) ((developedGraph X).point v) ((developedGraph X).point w) =
      ∠ (X u) (X v) (X w) :=
  ofComplex.symm.toLinearIsometry.toAffineIsometry.angle_map _ _ _

theorem IsStraightLift.complex_develop_apply {γ : Path (P.vertex p) (P.vertex q)}
    (h : IsStraightLift X γ) (t : I) :
    ofComplex.symm (P.develop X (γ t)) =
      AffineMap.lineMap ((developedGraph X).point p) ((developedGraph X).point q) t.val := by
  rw [h.develop_apply, develop_vertex, develop_vertex, AffineMap.lineMap_apply_module,
    map_add, map_smul, map_smul, AffineMap.lineMap_apply_module]
  rfl

theorem developedGraph_edgeLength (X : P.vertices → Point) :
    (developedGraph X).edgeLength = edgeWeight X := by
  funext e
  exact Sym2.inductionOn e fun u v => developedGraph_dist X u v

theorem developedGraph_walkLength (X : P.vertices → Point) (w : P.edgeGraph.Walk p q) :
    (developedGraph X).walkLength w = edgeWalkLength X w :=
  congrArg (fun f : Sym2 P.vertices → ℝ => (w.edges.map f).sum) (developedGraph_edgeLength X)

theorem developedGraph_d_G (X : P.vertices → Point) (p q : P.vertices) :
    (developedGraph X).d_G p q = graphDist X p q :=
  congrArg (fun f : P.edgeGraph.Walk p q → ℝ => sInf (Set.range f))
    (funext fun w => developedGraph_walkLength X w)

theorem developedGraph_score (X : P.vertices → Point) (p q : P.vertices) :
    (developedGraph X).score p q = score X p q := by
  rw [DevelopedGraph.score, developedGraph_d_G, developedGraph_dist, score]

theorem TestPlacement.card_le_polygonScale_pow (h : P.TestPlacement b X) :
    Nat.card P.vertices ≤ polygonScale b ^ 9 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, polygonScale_pow_nine]
  exact h.count

namespace IsTest

variable (h : IsTest b X p q)
include h

theorem developed_cutoff :
    (polygonScale b : ℝ) / 100 ≤ dist ((developedGraph X).point p) ((developedGraph X).point q) := by
  rw [cast_polygonScale, developedGraph_dist]
  exact h.separation

theorem developed_ne : (developedGraph X).point p ≠ (developedGraph X).point q :=
  ne_of_polygon_cutoff h.developed_cutoff

theorem developed_of_adj (e : P.edgeGraph.Adj p q) :
    (developedGraph X).StraightLiftCases p q ∧ (developedGraph X).score p q = 1 :=
  ⟨Or.inl e, (developedGraph X).score_eq_one_of_adj h.developed_ne e⟩

theorem not_followsEdge_of_not_adj (hne : ¬ P.edgeGraph.Adj p q)
    {γ : Path (P.vertex p) (P.vertex q)} (e : Sym2 ι) : ¬ FollowsEdge γ e := by
  intro he
  obtain ⟨rfl, _, _⟩ := he.of_vertices rfl rfl h.ne
  exact hne he.mem_edges

theorem exists_traversal_of_not_adj (hne : ¬ P.edgeGraph.Adj p q) :
    ∃ γ : Path (P.vertex p) (P.vertex q), IsStraightLift X γ ∧
      Set.MapsTo γ (Set.Ioo 0 1) P.interiorRegion ∧
      ∃ (a c : P.faces) (r : P.dual.Walk a c), TraversesFaces γ r ∧ 0 < r.darts.length := by
  obtain ⟨γ, hγ, hi⟩ := h.lift
  obtain ⟨a, c, r, hr⟩ := hγ.exists_traversed_path h.placement.nondegenerate
    h.placement.opposite (fun _ ht => notMem_range_vertex_of_mem_interiorRegion (hi ht))
    (h.not_followsEdge_of_not_adj hne)
  refine ⟨γ, hγ, hi, a, c, r, hr, List.length_pos_iff_ne_nil.mpr ?_⟩
  intro hempty
  have hac := (SimpleGraph.Walk.darts_eq_nil.mp hempty).eq
  subst c
  exact hne (edgeGraph_adj_iff_common_face.mpr ⟨h.ne, a,
    vertex_mem_simplex.mp hr.endpoints.1, vertex_mem_simplex.mp hr.endpoints.2⟩)

end IsTest

end Polygon

open Polygon

theorem hasScoreLifts_of_nonadjacent {b : ℕ}
    (hlift : ∀ {ι : Type} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
      {p q : P.vertices}, IsTest b X p q → ¬ P.edgeGraph.Adj p q →
        (developedGraph X).StraightLiftCases p q) :
    HasScoreLifts b (scoreSet b) := by
  rintro _ ⟨ι, inst, P, X, p, q, h, rfl⟩
  refine ⟨P.vertices, inferInstance, developedGraph X, p, q, h.placement.card_le_polygonScale_pow,
    h.developed_cutoff, ?_, developedGraph_score X p q⟩
  by_cases e : P.edgeGraph.Adj p q
  · exact (h.developed_of_adj e).1
  · exact hlift h e

end DelaunayDirect.WeakPrice.UnitPolygon
