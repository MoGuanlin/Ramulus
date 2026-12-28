module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonSeparation

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open SimpleGraph

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {f g a b u v : P.faces}
  {p : P.dual.Walk u v} {d : P.dual.Dart}

theorem mem_cutFaces_of_mem_support {q : P.dual.Walk f v} (hq : s(f, g) ∉ q.edges)
    (hu : u ∈ q.support) : u ∈ cutFaces f g :=
  mem_cutFaces.mpr (reachable_deleteEdges_iff_exists_walk.mpr
    ⟨q.takeUntil u hu, fun he => hq (q.edges_takeUntil_subset_edges hu he)⟩)

theorem endpoints_mem_cutFaces (hp : p.IsPath) (hd : d ∈ p.darts) :
    u ∈ cutFaces d.fst d.snd ∧ v ∈ cutFaces d.snd d.fst := by
  obtain ⟨q, r, rfl⟩ := (p.isSubwalk_toWalk_adj_iff_mem_darts).mpr hd
  rw [← Walk.append_assoc] at hp
  obtain ⟨_, hr, hqr⟩ := (Walk.isTrail_append q (.cons d.adj r)).mp hp.isTrail
  have hq : s(d.fst, d.snd) ∉ q.edges := fun he => hqr he List.mem_cons_self
  exact ⟨mem_cutFaces.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hq⟩).symm,
    mem_cutFaces_swap.mpr (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨r, ((Walk.isTrail_cons _ _).mp hr).2⟩)⟩

theorem mem_darts_iff_mem_cutFaces (hp : p.IsPath) :
    d ∈ p.darts ↔ u ∈ cutFaces d.fst d.snd ∧ v ∈ cutFaces d.snd d.fst := by
  refine ⟨endpoints_mem_cutFaces hp, fun ⟨hu, hv⟩ => ?_⟩
  have hcross : d.edge ∈ p.edges := mem_edges_of_mem_cutFaces d.adj hu hv p
  obtain ⟨e, he, hed⟩ := List.mem_map.mp hcross
  rcases (dart_edge_eq_iff e d).mp hed with rfl | rfl
  · exact he
  · exact (Finset.disjoint_left.mp (disjoint_cutFaces d.adj) hu
      (endpoints_mem_cutFaces hp he).1).elim

theorem cutFaces_ssubset_of_mem_of_notMem (h : P.dual.Adj f g)
    (ha : a ∈ cutFaces f g) (hf : f ∉ cutFaces a b) : cutFaces a b ⊂ cutFaces f g := by
  refine ⟨fun k hk => ?_, fun hs => hf (hs (self_mem_cutFaces f g))⟩
  refine (mem_cutFaces_or h k).resolve_right fun hg => ?_
  obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp (mem_cutFaces.mp hk)
  have he := mem_edges_of_mem_cutFaces h ha hg q
  exact hf (mem_cutFaces_of_mem_support hq (q.fst_mem_support_of_mem_edges he))

theorem pairwise_cutFaces_ssubset (hp : p.IsPath) :
    p.darts.Pairwise fun d e => cutFaces e.snd e.fst ⊂ cutFaces d.snd d.fst := by
  induction p with
  | nil => exact .nil
  | @cons f g v h q ih =>
    refine List.pairwise_cons.mpr ⟨fun e he => ?_, ih hp.of_cons⟩
    have hq : s(g, f) ∉ q.edges := by
      rw [Sym2.eq_swap]
      exact ((Walk.isTrail_cons _ _).mp hp.isTrail).2
    exact cutFaces_ssubset_of_mem_of_notMem h.symm
      (mem_cutFaces_of_mem_support hq (q.dart_snd_mem_support_of_mem_darts he))
      (Finset.disjoint_left.mp (disjoint_cutFaces e.adj) (endpoints_mem_cutFaces hp.of_cons he).1)

theorem strictAnti_cutFaces (hp : p.IsPath) :
    StrictAnti fun i : Fin p.darts.length =>
      cutFaces (p.darts.get i).snd (p.darts.get i).fst :=
  fun _ _ hij => (pairwise_cutFaces_ssubset hp).rel_get_of_lt hij

theorem subset_cutVertices_of_mem_cutFaces (hu : u ∈ cutFaces f g) :
    u.val ⊆ cutVertices f g :=
  fun _ hx => mem_cutVertices.mpr ⟨u, hu, hx⟩

theorem mem_cutFaces_iff_subset_cutVertices (h : P.dual.Adj f g) :
    u ∈ cutFaces f g ↔ u.val ⊆ cutVertices f g := by
  refine ⟨subset_cutVertices_of_mem_cutFaces, fun hs => ?_⟩
  refine (mem_cutFaces_or h u).resolve_right fun hu => ?_
  have hc := Finset.card_le_card (Finset.subset_inter hs (subset_cutVertices_of_mem_cutFaces hu))
  rw [card_face u.property, cutVertices_inter h, Sym2.card_toFinset] at hc
  split at hc <;> omega

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
