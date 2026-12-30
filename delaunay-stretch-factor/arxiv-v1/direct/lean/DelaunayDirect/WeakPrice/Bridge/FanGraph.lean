module

public import DelaunayDirect.WeakPrice.Bridge.FanPolygon
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonEdgeGraph

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.FanCap

variable {b : ℕ} (F : FanCap b)

theorem rimIndex_cases (i : Fin (F.J - 1)) :
    (∃ j : Fin (F.J - 1), i.val + 1 = j.val) ∨ i = F.lastRimIndex := by
  by_cases hi : i.val + 1 < F.J - 1
  · exact .inl ⟨⟨_, hi⟩, rfl⟩
  · have := F.lastRimIndex_spec
    right
    omega

namespace Base

variable {X : Type} {F : FanCap b} {G : WeightedGraph X} (B : F.Base G)

@[simp] theorem map_inl_mem_attach_edgeSet (p : Sym2 X) :
    p.map Sum.inl ∈ B.attach.graph.edgeSet ↔ p ∈ G.graph.edgeSet := by
  induction p using Sym2.inductionOn with
  | _ x y => exact Iff.rfl

theorem spokeEdge_mem_attach_edgeSet (i : Fin (F.J - 1)) :
    B.spokeEdge i ∈ B.attach.graph.edgeSet :=
  Or.inl rfl

theorem rimEdge_mem_attach_edgeSet (i : Fin (F.J - 1)) :
    B.rimEdge i ∈ B.attach.graph.edgeSet := by
  rw [rimEdge]
  rcases F.rimIndex_cases i with ⟨j, hij⟩ | rfl
  · rw [B.nextRim_of_succ hij]
    exact Or.inr hij
  · rw [nextRim_last]
    exact Or.inr ⟨rfl, F.lastRimIndex_spec⟩

private theorem mixed_edge {x : X} {i : Fin (F.J - 1)}
    (he : B.attach.graph.Adj (.inl x) (.inr i)) :
    s(.inl x, .inr i) ∈ Set.range B.spokeEdge ∪ Set.range B.rimEdge := by
  rcases he with rfl | ⟨rfl, hi⟩
  · exact .inl ⟨i, rfl⟩
  · have : i = F.lastRimIndex := by have := F.lastRimIndex_spec; omega
    subst i
    exact .inr ⟨_, by rw [rimEdge, nextRim_last]⟩

theorem attach_edgeSet :
    B.attach.graph.edgeSet = Sym2.map Sum.inl '' G.graph.edgeSet ∪
      (Set.range B.spokeEdge ∪ Set.range B.rimEdge) := by
  apply Set.Subset.antisymm
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      cases x <;> cases y
      · exact .inl ⟨s(_, _), he, rfl⟩
      · exact .inr (B.mixed_edge he)
      · rw [Sym2.eq_swap]
        exact .inr (B.mixed_edge he)
      · rename_i i j
        right
        right
        rcases he with hij | hji
        · exact ⟨i, by rw [rimEdge, B.nextRim_of_succ hij, Sym2.eq_swap]⟩
        · exact ⟨j, by rw [rimEdge, B.nextRim_of_succ hji]⟩
  · rintro e (⟨p, hp, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (B.map_inl_mem_attach_edgeSet p).mpr hp
    · exact B.spokeEdge_mem_attach_edgeSet i
    · exact B.rimEdge_mem_attach_edgeSet i

@[simp] theorem weight_map_inl (p : Sym2 X) :
    B.attach.weight (p.map Sum.inl) = G.weight p := by
  induction p using Sym2.inductionOn with
  | _ x y => rfl

@[simp] theorem weight_inl (x y : X) :
    B.attach.weight s(.inl x, .inl y) = G.weight s(x, y) := rfl

theorem develop_nextRim (i : Fin (F.J - 1)) :
    B.develop (B.nextRim i) = F.point (i.val + 2) := by
  rcases F.rimIndex_cases i with ⟨j, hij⟩ | rfl
  · rw [B.nextRim_of_succ hij, develop, ← hij]
  · rw [nextRim_last, develop_v, F.lastRimIndex_spec]

@[simp] theorem weight_spokeEdge (i : Fin (F.J - 1)) :
    B.attach.weight (B.spokeEdge i) = F.spoke (i.val + 1) := by
  change dist (B.develop (.inl B.u)) (F.point (i.val + 1)) = _
  rw [develop_u, dist_comm, F.dist_spoke (by omega) (by omega)]

@[simp] theorem weight_nextSpoke (i : Fin (F.J - 1)) :
    B.attach.weight (B.nextSpoke i) = F.spoke (i.val + 2) := by
  rcases F.rimIndex_cases i with ⟨j, hij⟩ | rfl
  · rw [nextSpoke, B.nextRim_of_succ hij]
    exact (B.weight_spokeEdge j).trans (by rw [← hij])
  · rw [nextSpoke, nextRim_last, weight_inl, B.length_eq, F.lastRimIndex_spec, F.spoke_J]

@[simp] theorem weight_rimEdge (i : Fin (F.J - 1)) :
    B.attach.weight (B.rimEdge i) = 1 := by
  rw [rimEdge, Sym2.eq_swap]
  change dist (F.point (i.val + 1)) (B.develop (B.nextRim i)) = 1
  rw [develop_nextRim]
  exact F.dist_step (i.val + 1)

theorem weight_firstSpoke : B.attach.weight (B.spokeEdge F.firstRimIndex) = 1 := by
  rw [weight_spokeEdge, firstRimIndex_val, F.spoke_one]

theorem one_le_weight (hG : ∀ e ∈ G.graph.edgeSet, 1 ≤ G.weight e)
    (e : Sym2 (F.WithFan X)) (he : e ∈ B.attach.graph.edgeSet) : 1 ≤ B.attach.weight e := by
  rw [attach_edgeSet] at he
  rcases he with ⟨p, hp, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [weight_map_inl]
    exact hG p hp
  · rw [weight_spokeEdge]
    exact F.one_le_spoke (by omega) (by omega)
  · exact (B.weight_rimEdge i).ge

variable [DecidableEq X] {P : Polygon X} (h : s(B.u, B.v) ∈ P.boundary)

theorem fanPolygon_edges_union :
    ((B.fanPolygon h).edges : Set (Sym2 (F.WithFan X))) = Sym2.map Sum.inl '' (P.edges : Set _) ∪
      (Set.range B.spokeEdge ∪ Set.range B.rimEdge) := by
  have hold : ((F.oldPolygon P).edges : Set (Sym2 (F.WithFan X))) =
      Sym2.map Sum.inl '' (P.edges : Set _) := by
    rw [oldPolygon, Polygon.edges_relabel, Finset.coe_map]
    rfl
  rw [← hold]
  apply Set.Subset.antisymm
  · intro e he
    obtain ⟨f, hf, hs⟩ := Finset.mem_biUnion.mp he
    rcases (B.mem_fanPolygon_faces_iff h f).mp hf with ⟨i, rfl⟩ | hf
    · rw [B.faceSides_fanFace] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · rcases F.rimIndex_cases i with ⟨j, hij⟩ | rfl
        · rw [nextSpoke, B.nextRim_of_succ hij]
          exact .inr (.inl ⟨j, rfl⟩)
        · rw [nextSpoke, nextRim_last]
          exact .inl ((F.oldPolygon P).boundary_subset_edges (B.base_mem_oldPolygon_boundary h))
      · exact .inr (.inl ⟨i, rfl⟩)
      · exact .inr (.inr ⟨i, rfl⟩)
    · exact .inl (Finset.mem_biUnion.mpr ⟨f, hf, hs⟩)
  · rintro e (he | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨f, hf, hs⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨f, (B.mem_fanPolygon_faces_iff h f).mpr (.inr hf), hs⟩
    · exact Finset.mem_biUnion.mpr
        ⟨_, B.fanFace_mem_fanPolygon_faces h i, by simp [faceSides_fanFace]⟩
    · exact (B.fanPolygon h).boundary_subset_edges (B.rimEdge_mem_fanPolygon_boundary h i)

theorem fanPolygon_edges (hG : (P.edges : Set (Sym2 X)) = G.graph.edgeSet) :
    ((B.fanPolygon h).edges : Set (Sym2 (F.WithFan X))) = B.attach.graph.edgeSet := by
  rw [fanPolygon_edges_union, hG, attach_edgeSet]

theorem mem_fanPolygon_edges_iff (hG : (P.edges : Set (Sym2 X)) = G.graph.edgeSet)
    (e : Sym2 (F.WithFan X)) :
    e ∈ (B.fanPolygon h).edges ↔ e ∈ B.attach.graph.edgeSet := by
  rw [← B.fanPolygon_edges h hG, Finset.mem_coe]

theorem fanPolygon_adj_iff (hG : (P.edges : Set (Sym2 X)) = G.graph.edgeSet)
    (u v : (B.fanPolygon h).vertices) :
    (B.fanPolygon h).edgeGraph.Adj u v ↔ B.attach.graph.Adj u.val v.val :=
  B.mem_fanPolygon_edges_iff h hG _

variable [Fintype X] (hP : P.vertices = Finset.univ)

def fanPolygonVertex : F.WithFan X ≃ (B.fanPolygon h).vertices where
  toFun x := ⟨x, by rw [B.fanPolygon_vertices_eq_univ h hP]; exact Finset.mem_univ _⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem fanPolygonVertex_val (x : F.WithFan X) :
    (B.fanPolygonVertex h hP x).val = x := rfl

theorem fanPolygonVertex_adj_iff (hG : (P.edges : Set (Sym2 X)) = G.graph.edgeSet)
    (x y : F.WithFan X) :
    (B.fanPolygon h).edgeGraph.Adj (B.fanPolygonVertex h hP x) (B.fanPolygonVertex h hP y) ↔
      B.attach.graph.Adj x y :=
  B.fanPolygon_adj_iff h hG _ _

def fanPolygonGraphIso (hG : (P.edges : Set (Sym2 X)) = G.graph.edgeSet) :
    B.attach.graph ≃g (B.fanPolygon h).edgeGraph where
  toEquiv := B.fanPolygonVertex h hP
  map_rel_iff' := B.fanPolygonVertex_adj_iff h hP hG _ _

@[simp] theorem fanPolygonGraphIso_apply (hG : (P.edges : Set (Sym2 X)) = G.graph.edgeSet)
    (x : F.WithFan X) :
    B.fanPolygonGraphIso h hP hG x = B.fanPolygonVertex h hP x := rfl

@[simp] theorem fanPolygonGraphIso_symm_apply (hG : (P.edges : Set (Sym2 X)) = G.graph.edgeSet)
    (v : (B.fanPolygon h).vertices) :
    (B.fanPolygonGraphIso h hP hG).symm v = v.val := rfl

end Base

end DelaunayDirect.WeakPrice.UnitPolygon.FanCap
