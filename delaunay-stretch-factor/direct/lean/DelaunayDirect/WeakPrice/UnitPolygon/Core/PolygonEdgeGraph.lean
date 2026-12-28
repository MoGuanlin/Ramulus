module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelVertexSubdivision

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {u v w : P.vertices} {f g : P.faces}

def edgeGraph (P : Polygon ι) : SimpleGraph P.vertices where
  Adj u v := s(u.val, v.val) ∈ P.edges
  symm := ⟨fun _ _ h => by rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨fun _ h => (edge_vertices h).1 rfl⟩

theorem edgeGraph_adj : P.edgeGraph.Adj u v ↔ s(u.val, v.val) ∈ P.edges := Iff.rfl

instance (P : Polygon ι) : DecidableRel P.edgeGraph.Adj :=
  fun _ _ => decidable_of_iff _ edgeGraph_adj.symm

theorem edgeGraph_adj_iff_common_face : P.edgeGraph.Adj u v ↔
    u ≠ v ∧ ∃ f : P.faces, u.val ∈ f.val ∧ v.val ∈ f.val := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := Finset.mem_biUnion.mp (edgeGraph_adj.mp h)
    exact ⟨h.ne, ⟨s, hs⟩, (Geometry.mk_mem_faceSides.mp he).2⟩
  · rintro ⟨hne, f, hu, hv⟩
    exact Finset.mem_biUnion.mpr ⟨_, f.property,
      Geometry.mk_mem_faceSides.mpr ⟨Subtype.val_injective.ne hne, hu, hv⟩⟩

theorem edgeGraph_reachable_of_mem_face (hu : u.val ∈ f.val) (hv : v.val ∈ f.val) :
    P.edgeGraph.Reachable u v := by
  by_cases h : u = v
  · subst v
    exact .rfl
  exact (edgeGraph_adj_iff_common_face.mpr ⟨h, f, hu, hv⟩).reachable

private theorem edgeGraph_reachable_along (p : P.dual.Walk f g)
    (hu : u.val ∈ f.val) (hv : v.val ∈ g.val) : P.edgeGraph.Reachable u v := by
  induction p generalizing u with
  | nil => exact edgeGraph_reachable_of_mem_face hu hv
  | cons h _ ih =>
    obtain ⟨a, _, _, _, _, hf, hg, _⟩ := exists_adjacent_triples h
    exact (edgeGraph_reachable_of_mem_face (v := a) hu (by simp [hf])).trans
      (ih (u := a) (by simp [hg]) hv)

theorem edgeGraph_connected (P : Polygon ι) : P.edgeGraph.Connected := by
  have : Nonempty P.vertices := Finset.nonempty_coe_sort.mpr
    (Finset.card_pos.mp (lt_of_lt_of_le (by decide) P.three_le_card_vertices))
  refine ⟨fun u v => ?_⟩
  obtain ⟨f, hf, hu⟩ := mem_vertices.mp u.property
  obtain ⟨g, hg, hv⟩ := mem_vertices.mp v.property
  obtain ⟨p⟩ := P.dual_connected ⟨f, hf⟩ ⟨g, hg⟩
  exact edgeGraph_reachable_along p hu hv

def edgeWeight (X : P.vertices → Point) : Sym2 P.vertices → ℝ :=
  Sym2.lift ⟨fun a b => dist (X a) (X b), fun _ _ => dist_comm ..⟩

@[simp] theorem edgeWeight_mk (X : P.vertices → Point) (u v : P.vertices) :
    edgeWeight X s(u, v) = dist (X u) (X v) := rfl

theorem edgeWeight_nonneg (X : P.vertices → Point) (e : Sym2 P.vertices) :
    0 ≤ edgeWeight X e :=
  Sym2.inductionOn e fun a b => (dist_nonneg : 0 ≤ dist (X a) (X b))

def edgeWalkLength (X : P.vertices → Point) (p : P.edgeGraph.Walk u v) : ℝ :=
  (p.edges.map (edgeWeight X)).sum

@[simp] theorem edgeWalkLength_nil (X : P.vertices → Point) (u : P.vertices) :
    edgeWalkLength X (.nil : P.edgeGraph.Walk u u) = 0 := rfl

@[simp] theorem edgeWalkLength_cons (X : P.vertices → Point) (h : P.edgeGraph.Adj u v)
    (p : P.edgeGraph.Walk v w) :
    edgeWalkLength X (p.cons h) = dist (X u) (X v) + edgeWalkLength X p := rfl

@[simp] theorem edgeWalkLength_append (X : P.vertices → Point)
    (p : P.edgeGraph.Walk u v) (q : P.edgeGraph.Walk v w) :
    edgeWalkLength X (p.append q) = edgeWalkLength X p + edgeWalkLength X q := by
  simp [edgeWalkLength, SimpleGraph.Walk.edges_append]

@[simp] theorem edgeWalkLength_reverse (X : P.vertices → Point) (p : P.edgeGraph.Walk u v) :
    edgeWalkLength X p.reverse = edgeWalkLength X p := by
  simp [edgeWalkLength, SimpleGraph.Walk.edges_reverse]

theorem edgeWalkLength_bypass_le (X : P.vertices → Point) (p : P.edgeGraph.Walk u v) :
    edgeWalkLength X p.bypass ≤ edgeWalkLength X p := by
  apply (p.edges_bypass_sublist_edges.map (edgeWeight X)).sum_le_sum
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact edgeWeight_nonneg X e

theorem intrinsicDist_eq_dist_of_adj (X : P.vertices → Point) (h : P.edgeGraph.Adj u v) :
    intrinsicDist X (P.vertex u) (P.vertex v) = dist (X u) (X v) := by
  obtain ⟨f, hu, hv⟩ := (edgeGraph_adj_iff_common_face.mp h).2
  rw [intrinsicDist_eq_dist_of_mem_face X (u := f) (vertex_mem_simplex.mpr hu)
    (vertex_mem_simplex.mpr hv), develop_vertex, develop_vertex]

theorem intrinsicDist_le_edgeWalkLength (X : P.vertices → Point) (p : P.edgeGraph.Walk u v) :
    intrinsicDist X (P.vertex u) (P.vertex v) ≤ edgeWalkLength X p := by
  induction p with
  | nil => rw [edgeWalkLength_nil, intrinsicDist_self X (vertex_mem_realization _)]
  | @cons a b c h _ ih =>
    rw [edgeWalkLength_cons, ← intrinsicDist_eq_dist_of_adj X h]
    exact (intrinsicDist_triangle X (vertex_mem_realization a) (vertex_mem_realization b)
      (vertex_mem_realization c)).trans (add_le_add le_rfl ih)

def graphDist (X : P.vertices → Point) (u v : P.vertices) : ℝ :=
  sInf (Set.range fun p : P.edgeGraph.Walk u v => edgeWalkLength X p)

theorem graphDist_le_edgeWalkLength (X : P.vertices → Point) (p : P.edgeGraph.Walk u v) :
    graphDist X u v ≤ edgeWalkLength X p := by
  refine csInf_le ⟨intrinsicDist X (P.vertex u) (P.vertex v), ?_⟩ ⟨p, rfl⟩
  rintro _ ⟨q, rfl⟩
  exact intrinsicDist_le_edgeWalkLength X q

theorem exists_shortest_edgePath (X : P.vertices → Point) (u v : P.vertices) :
    ∃ p : P.edgeGraph.Path u v, edgeWalkLength X p.val = graphDist X u v := by
  obtain ⟨q⟩ := P.edgeGraph_connected u v
  have : Nonempty (P.edgeGraph.Path u v) := ⟨q.toPath⟩
  obtain ⟨p, hp⟩ := Finite.exists_min fun p : P.edgeGraph.Path u v => edgeWalkLength X p.val
  refine ⟨p, le_antisymm (le_csInf ⟨_, q, rfl⟩ ?_) (graphDist_le_edgeWalkLength X p.val)⟩
  rintro _ ⟨r, rfl⟩
  exact (hp r.toPath).trans (edgeWalkLength_bypass_le X r)

theorem intrinsicDist_le_graphDist (X : P.vertices → Point) (u v : P.vertices) :
    intrinsicDist X (P.vertex u) (P.vertex v) ≤ graphDist X u v := by
  obtain ⟨p, hp⟩ := exists_shortest_edgePath X u v
  exact (intrinsicDist_le_edgeWalkLength X p.val).trans_eq hp

theorem dist_le_graphDist (X : P.vertices → Point) (u v : P.vertices) :
    dist (X u) (X v) ≤ graphDist X u v := by
  have h := dist_develop_le_intrinsicDist X (vertex_mem_realization u) (vertex_mem_realization v)
  rw [develop_vertex, develop_vertex] at h
  exact h.trans (intrinsicDist_le_graphDist X u v)

theorem graphDist_nonneg (X : P.vertices → Point) (u v : P.vertices) :
    0 ≤ graphDist X u v :=
  dist_nonneg.trans (dist_le_graphDist X u v)

@[simp] theorem graphDist_self (X : P.vertices → Point) (u : P.vertices) :
    graphDist X u u = 0 :=
  le_antisymm (graphDist_le_edgeWalkLength X (.nil : P.edgeGraph.Walk u u))
    (graphDist_nonneg X u u)

theorem graphDist_comm (X : P.vertices → Point) (u v : P.vertices) :
    graphDist X u v = graphDist X v u := by
  have h (a b : P.vertices) : graphDist X a b ≤ graphDist X b a := by
    obtain ⟨p, hp⟩ := exists_shortest_edgePath X b a
    simpa [hp] using graphDist_le_edgeWalkLength X p.val.reverse
  exact le_antisymm (h u v) (h v u)

theorem graphDist_triangle (X : P.vertices → Point) (u v w : P.vertices) :
    graphDist X u w ≤ graphDist X u v + graphDist X v w := by
  obtain ⟨p, hp⟩ := exists_shortest_edgePath X u v
  obtain ⟨q, hq⟩ := exists_shortest_edgePath X v w
  simpa [hp, hq] using graphDist_le_edgeWalkLength X (p.val.append q.val)

theorem graphDist_eq_dist_of_adj (X : P.vertices → Point) (h : P.edgeGraph.Adj u v) :
    graphDist X u v = dist (X u) (X v) := by
  refine le_antisymm ?_ (dist_le_graphDist X u v)
  simpa [SimpleGraph.Adj.toWalk] using graphDist_le_edgeWalkLength X h.toWalk

def EdgeAdmissible (X : P.vertices → Point) (h : P.vertices → ℝ) : Prop :=
  ∀ ⦃u v : P.vertices⦄, P.edgeGraph.Adj u v → |h u - h v| ≤ dist (X u) (X v)

variable {h : P.vertices → ℝ}

theorem EdgeAdmissible.on_face (hh : EdgeAdmissible X h)
    (hf : {u.val, v.val, w.val} ∈ P.faces) :
    |h u - h v| ≤ dist (X u) (X v) ∧ |h u - h w| ≤ dist (X u) (X w) ∧
      |h v - h w| ≤ dist (X v) (X w) := by
  obtain ⟨huv, huw, hvw⟩ := edges_of_face hf
  exact ⟨hh huv, hh huw, hh hvw⟩

theorem EdgeAdmissible.le_edgeWalkLength (hh : EdgeAdmissible X h) (p : P.edgeGraph.Walk u v) :
    |h u - h v| ≤ edgeWalkLength X p := by
  induction p with
  | nil => simp
  | cons e _ ih => exact (abs_sub_le _ _ _).trans (add_le_add (hh e) ih)

theorem EdgeAdmissible.le_graphDist (hh : EdgeAdmissible X h) (u v : P.vertices) :
    |h u - h v| ≤ graphDist X u v := by
  obtain ⟨p, hp⟩ := exists_shortest_edgePath X u v
  exact (hh.le_edgeWalkLength p.val).trans_eq hp

theorem edgeAdmissible_graphDist (X : P.vertices → Point) (p : P.vertices) :
    EdgeAdmissible X (graphDist X p) := by
  intro u v e
  rw [← graphDist_eq_dist_of_adj X e, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨?_, graphDist_triangle X p u v⟩
  rw [graphDist_comm X u v]
  exact graphDist_triangle X p v u

theorem graphDist_le_iff_labels {r : ℝ} :
    graphDist X u v ≤ r ↔ ∀ h, EdgeAdmissible X h → h v - h u ≤ r := by
  refine ⟨fun hr _ hh => (abs_sub_le_iff.mp (hh.le_graphDist u v)).2.trans hr, fun hr => ?_⟩
  simpa using hr _ (edgeAdmissible_graphDist X u)

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
