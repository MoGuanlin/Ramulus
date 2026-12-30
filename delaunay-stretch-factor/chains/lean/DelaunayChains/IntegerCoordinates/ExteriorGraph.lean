import DelaunayChains.IntegerCoordinates.EdgeCount
import DelaunayChains.IntegerCoordinates.ExteriorRays

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical OnePoint

variable {X : Finset Pt} (DX : DelaunayTriangulation X) {u v : X}

def exteriorGraph : SimpleGraph (Option X) where
  Adj
    | some a, some b => DX.graph.Adj a b
    | none, some a | some a, none => a.val ∈ hullSites X
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    exacts [h, h, h, SimpleGraph.Adj.symm (G := DX.graph) h]⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    exact (show DX.graph.Adj a a from h).ne rfl⟩

@[simp] theorem exteriorGraph_adj_some_some :
    (exteriorGraph DX).Adj (some u) (some v) ↔ DX.graph.Adj u v := Iff.rfl

@[simp] theorem exteriorGraph_adj_none_some :
    (exteriorGraph DX).Adj none (some u) ↔ u.val ∈ hullSites X := Iff.rfl

@[simp] theorem exteriorGraph_adj_some_none :
    (exteriorGraph DX).Adj (some u) none ↔ u.val ∈ hullSites X := Iff.rfl

open Filter Topology in
theorem exists_exteriorRays :
    ∃ c ∈ interior (convexHull ℝ (X : Set Pt)),
      (∀ u : X, (exteriorGraph DX).Adj none (some u) →
        exteriorRay c u.val ∩ convexHull ℝ (X : Set Pt) = {u.val} ∧
        Tendsto (fun t : ℝ => (AffineMap.lineMap c u.val t : OnePoint Pt)) atTop (𝓝 ∞)) ∧
      (hullSites X : Set Pt).PairwiseDisjoint (exteriorRay c) := by
  obtain ⟨c, hc⟩ := hull_interior_nonempty DX
  have hK := convex_convexHull ℝ (X : Set Pt)
  have hk := X.finite_toSet.isCompact_convexHull ℝ
  refine ⟨c, hc, fun u hu => ?_, fun _ hp _ hq hne => exteriorRay_disjoint hK hk hc
    (mem_hullSites.mp hp).2 (mem_hullSites.mp hq).2 hne⟩
  have hf := (mem_hullSites.mp ((exteriorGraph_adj_none_some DX).mp hu)).2
  have hne : c ≠ u.val := fun he => hf.2 (he ▸ hc)
  exact ⟨exteriorRay_inter_hull hK hk.isClosed hc hf, (exteriorRay_param hne).2.2⟩

theorem hullSite_of_mem_boundaryEdge {e : Sym2 X} (he : e ∈ boundaryEdges X) (hu : u ∈ e) :
    u.val ∈ hullSites X :=
  mem_hullSites.mpr ⟨u.property, boundaryEdge_subset_frontier he
    ((site_mem_boundaryEdge_iff he).mpr hu)⟩

include DX in
theorem exists_hullSite : ∃ u : X, u.val ∈ hullSites X := by
  obtain ⟨c, hc⟩ := hull_interior_nonempty DX
  obtain ⟨e, he, _⟩ := fanRegion_cover DX hc c (interior_subset hc)
  obtain ⟨u, hu⟩ := e.toFinset_nonempty
  exact ⟨u, hullSite_of_mem_boundaryEdge he (Sym2.mem_toFinset.mp hu)⟩

theorem exteriorGraph_connected : (exteriorGraph DX).Connected := by
  obtain ⟨a, ha⟩ := exists_hullSite DX
  let f : DX.graph →g exteriorGraph DX := ⟨some, fun {_ _} h => h⟩
  have h : (exteriorGraph DX).Adj none (some a) := ha
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨none, ?_⟩
  rintro (_ | b)
  · exact .rfl
  exact h.reachable.trans ((DX.reachable a b).map f)

def siteEdges : Finset (Sym2 (Option X)) :=
  DX.graph.edgeFinset.map Function.Embedding.some.sym2Map

def apexEdges (X : Finset Pt) : Finset (Sym2 (Option X)) :=
  ((hullSites X).subtype (· ∈ X)).map (Function.Embedding.some.trans (Sym2.mkEmbedding none))

theorem disjoint_siteEdges_apexEdges : Disjoint (siteEdges DX) (apexEdges X) := by
  refine Finset.disjoint_left.mpr fun e he ha => ?_
  obtain ⟨a, _, rfl⟩ := mem_map.mp he
  obtain ⟨b, _, hb⟩ := mem_map.mp ha
  have hn : none ∈ a.map some := by
    change s(none, some b) = a.map some at hb
    rw [← hb]
    exact Sym2.mem_mk_left ..
  obtain ⟨_, _, h⟩ := Sym2.mem_map.mp hn
  cases h

theorem edgeFinset_exteriorGraph :
    (exteriorGraph DX).edgeFinset = siteEdges DX ∪ apexEdges X := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, mem_union, siteEdges, apexEdges, mem_map, mem_map]
  constructor
  · refine Sym2.inductionOn e ?_
    rintro (_ | a) (_ | b) h
    · exact (((exteriorGraph DX).mem_edgeSet.mp h).ne rfl).elim
    · exact .inr ⟨b, mem_subtype.mpr ((exteriorGraph DX).mem_edgeSet.mp h), rfl⟩
    · exact .inr ⟨a, mem_subtype.mpr ((exteriorGraph DX).mem_edgeSet.mp h), Sym2.eq_swap⟩
    · exact .inl ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr
        (DX.graph.mem_edgeSet.mpr ((exteriorGraph DX).mem_edgeSet.mp h)), rfl⟩
  rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · induction a using Sym2.inductionOn with
    | _ a b =>
      exact (exteriorGraph DX).mem_edgeSet.mpr
        (DX.graph.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp ha))
  exact (exteriorGraph DX).mem_edgeSet.mpr (mem_subtype.mp ha)

theorem card_exteriorVertices (X : Finset Pt) : Fintype.card (Option X) = X.card + 1 := by
  rw [Fintype.card_option, Fintype.card_coe]

theorem card_siteEdges : (siteEdges DX).card = DX.graph.edgeFinset.card :=
  card_map _

theorem card_apexEdges (X : Finset Pt) : (apexEdges X).card = (hullSites X).card := by
  rw [apexEdges, card_map, card_subtype, filter_eq_self.mpr (fun _ h => (mem_hullSites.mp h).1)]

theorem card_exteriorGraph_edges_add : (exteriorGraph DX).edgeFinset.card + 3 = 3 * X.card := by
  rw [edgeFinset_exteriorGraph, card_union_of_disjoint (disjoint_siteEdges_apexEdges DX),
    card_siteEdges, card_apexEdges, add_right_comm, card_edges_add]

theorem card_exteriorGraph_edges : (exteriorGraph DX).edgeFinset.card = 3 * X.card - 3 := by
  rw [← card_exteriorGraph_edges_add DX, Nat.add_sub_cancel]

end DelaunayChains.IntegerCoordinates
