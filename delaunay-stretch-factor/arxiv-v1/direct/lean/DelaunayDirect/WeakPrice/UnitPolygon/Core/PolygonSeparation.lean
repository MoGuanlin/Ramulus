module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonDual
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open SimpleGraph

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {x : ι} {f g u v : P.faces}

theorem mem_boundaryFace_of_mem_earFace {a b c : ι} (hab : s(a, b) ∈ P.boundary)
    (hc : c ∉ P.vertices) (he : x ∈ (earFace hab hc).val) (hx : x ∈ P.vertices) :
    x ∈ (boundaryFace hab).val := by
  have hm := Finset.mem_inter.mpr ⟨he, hx⟩
  rw [earFace_val, ear_inter_vertices hab hc] at hm
  obtain ⟨_, ha, hb⟩ := Geometry.mk_mem_faceSides.mp (side_boundaryFace hab)
  exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb) hm

theorem exists_dual_walk_of_mem (hf : x ∈ f.val) (hg : x ∈ g.val) :
    ∃ p : P.dual.Walk f g, ∀ k ∈ p.support, x ∈ k.val := by
  induction P using inductionOn with
  | base hab hac hbc =>
    have hfg : f = g := Subtype.ext ((Finset.mem_singleton.mp f.property).trans
      (Finset.mem_singleton.mp g.property).symm)
    subst g
    exact ⟨.nil, by simpa only [Walk.support_nil, List.mem_singleton, forall_eq] using hf⟩
  | step Q hab hc ih =>
    have old {u v : Q.faces} (hu : x ∈ u.val) (hv : x ∈ v.val) :
        ∃ p : (Q.attach hab hc).dual.Walk (dualAttach hab hc u) (dualAttach hab hc v),
          ∀ k ∈ p.support, x ∈ k.val := by
      obtain ⟨p, hp⟩ := ih hu hv
      refine ⟨p.map (dualAttach hab hc).toHom, fun k hk => ?_⟩
      rw [Walk.support_map, List.mem_map] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      exact hp j hj
    have ear {v : Q.faces} (he : x ∈ (earFace hab hc).val) (hv : x ∈ v.val) :
        ∃ p : (Q.attach hab hc).dual.Walk (earFace hab hc) (dualAttach hab hc v),
          ∀ k ∈ p.support, x ∈ k.val := by
      have hb := mem_boundaryFace_of_mem_earFace hab hc he (mem_vertices.mpr ⟨_, v.property, hv⟩)
      obtain ⟨p, hp⟩ := old hb hv
      refine ⟨.cons ((earFace_adj_iff hab hc _).mpr rfl) p, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact he
      · exact hp k hk
    rcases eq_earFace_or hab hc f with rfl | ⟨u, rfl⟩ <;>
      rcases eq_earFace_or hab hc g with rfl | ⟨v, rfl⟩
    · exact ⟨.nil, by simpa only [Walk.support_nil, List.mem_singleton, forall_eq] using hf⟩
    · exact ear hf hg
    · obtain ⟨p, hp⟩ := ear hg (v := u) hf
      exact ⟨p.reverse, by simpa only [Walk.support_reverse, List.mem_reverse] using hp⟩
    · exact old hf hg

def cutFaces (f g : P.faces) : Finset P.faces :=
  Finset.univ.filter ((P.dual.deleteEdges {s(f, g)}).Reachable f)

theorem mem_cutFaces : u ∈ cutFaces f g ↔ (P.dual.deleteEdges {s(f, g)}).Reachable f u := by
  simp only [cutFaces, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_cutFaces_swap : u ∈ cutFaces g f ↔ (P.dual.deleteEdges {s(f, g)}).Reachable g u := by
  rw [mem_cutFaces, Sym2.eq_swap]

@[simp] theorem self_mem_cutFaces (f g : P.faces) : f ∈ cutFaces f g :=
  mem_cutFaces.mpr .rfl

theorem not_reachable_delete_dual_edge (h : P.dual.Adj f g) :
    ¬ (P.dual.deleteEdges {s(f, g)}).Reachable f g :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp P.dual_isTree.isAcyclic h)

theorem not_reachable_of_mem_cutFaces (h : P.dual.Adj f g) (hu : u ∈ cutFaces f g)
    (hv : v ∈ cutFaces g f) : ¬ (P.dual.deleteEdges {s(f, g)}).Reachable u v := by
  intro huv
  exact not_reachable_delete_dual_edge h
    (((mem_cutFaces.mp hu).trans huv).trans (mem_cutFaces_swap.mp hv).symm)

theorem mem_edges_of_mem_cutFaces (h : P.dual.Adj f g) (hu : u ∈ cutFaces f g)
    (hv : v ∈ cutFaces g f) (p : P.dual.Walk u v) : s(f, g) ∈ p.edges :=
  p.mem_edges_of_not_reachable_deleteEdges (not_reachable_of_mem_cutFaces h hu hv)

theorem disjoint_cutFaces (h : P.dual.Adj f g) : Disjoint (cutFaces f g) (cutFaces g f) :=
  Finset.disjoint_left.mpr fun _ hu hv => not_reachable_of_mem_cutFaces h hu hv .rfl

theorem mem_cutFaces_or (h : P.dual.Adj f g) (u : P.faces) :
    u ∈ cutFaces f g ∨ u ∈ cutFaces g f := by
  rw [mem_cutFaces, mem_cutFaces_swap]
  refine or_iff_not_imp_left.mpr fun hfu => ?_
  obtain ⟨p, hp⟩ := (P.dual_connected f u).exists_isPath
  by_contra hgu
  exact hp.isTrail.notMem_edges_of_not_reachable (not_reachable_delete_dual_edge h)
    (fun hug => hgu hug.symm) (p.mem_edges_of_not_reachable_deleteEdges hfu)

def cutVertices (f g : P.faces) : Finset ι := (cutFaces f g).biUnion Subtype.val

theorem mem_cutVertices : x ∈ cutVertices f g ↔ ∃ u ∈ cutFaces f g, x ∈ u.val :=
  Finset.mem_biUnion

theorem inter_subset_hinge_of_mem_cutFaces (h : P.dual.Adj f g) (hu : u ∈ cutFaces f g)
    (hv : v ∈ cutFaces g f) :
    u.val ∩ v.val ⊆ (P.dualEdgeEquiv ⟨s(f, g), h⟩).val.toFinset := by
  rw [← shared_vertices_of_dual_adj h]
  intro x hx
  obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx
  obtain ⟨p, hp⟩ := exists_dual_walk_of_mem hxu hxv
  have he := mem_edges_of_mem_cutFaces h hu hv p
  exact Finset.mem_inter.mpr ⟨hp f (p.fst_mem_support_of_mem_edges he),
    hp g (p.snd_mem_support_of_mem_edges he)⟩

theorem cutVertices_inter (h : P.dual.Adj f g) :
    cutVertices f g ∩ cutVertices g f = (P.dualEdgeEquiv ⟨s(f, g), h⟩).val.toFinset := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨u, hu, hxu⟩ := mem_cutVertices.mp hx₁
    obtain ⟨v, hv, hxv⟩ := mem_cutVertices.mp hx₂
    exact inter_subset_hinge_of_mem_cutFaces h hu hv (Finset.mem_inter.mpr ⟨hxu, hxv⟩)
  · rw [← shared_vertices_of_dual_adj h]
    intro x hx
    obtain ⟨hf, hg⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨mem_cutVertices.mpr ⟨f, self_mem_cutFaces f g, hf⟩,
      mem_cutVertices.mpr ⟨g, self_mem_cutFaces g f, hg⟩⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
