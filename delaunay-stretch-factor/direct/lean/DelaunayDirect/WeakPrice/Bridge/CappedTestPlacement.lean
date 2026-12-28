module

public import DelaunayDirect.WeakPrice.Bridge.CappedPolygon

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Geometry EuclideanGeometry Real

namespace FanCap.Base

variable {b : ℕ} {ι : Type} {F : FanCap b} {G : WeightedGraph ι} (B : F.Base G)

def exposedSides : Set (Sym2 (F.WithFan ι)) :=
  insert (B.spokeEdge F.firstRimIndex) (Set.range B.rimEdge)

theorem map_inl_notMem_exposedSides (p : Sym2 ι) : p.map Sum.inl ∉ B.exposedSides := by
  induction p using Sym2.inductionOn with
  | _ x y => simp [exposedSides, spokeEdge, rimEdge]

variable [DecidableEq ι] {P : Polygon ι} (h : s(B.u, B.v) ∈ P.boundary)

theorem exposedSides_subset_boundary : B.exposedSides ⊆ (B.fanPolygon h).boundary := by
  rintro e (rfl | ⟨i, rfl⟩)
  · exact (B.spokeEdge_mem_fanPolygon_boundary_iff h _).mpr rfl
  · exact B.rimEdge_mem_fanPolygon_boundary h i

theorem map_inl_mem_fanPolygon_boundary_iff (p : Sym2 ι) :
    p.map Sum.inl ∈ (B.fanPolygon h).boundary ↔ p ≠ s(B.u, B.v) ∧ p ∈ P.boundary := by
  induction p using Sym2.inductionOn with
  | _ x y => exact B.inl_mem_fanPolygon_boundary_iff h x y

theorem fanPolygon_boundary_cases {e : Sym2 (F.WithFan ι)}
    (he : e ∈ (B.fanPolygon h).boundary) :
    e ∈ B.exposedSides ∨ ∃ p ∈ P.boundary, p.map Sum.inl = e := by
  rw [fanPolygon_boundary, Finset.mem_insert, Finset.mem_union] at he
  rcases he with rfl | he | he
  · exact .inl (.inl rfl)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact .inl (.inr ⟨i, rfl⟩)
  · rw [oldPolygon, Polygon.boundary_relabel] at he
    exact .inr (Finset.mem_map.mp (Finset.mem_erase.mp he).2)

theorem fanPolygon_old_boundary_triple {x y w : (B.fanPolygon h).vertices} {p : Sym2 ι}
    (hf : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (hb : s(x.val, y.val) ∈ (B.fanPolygon h).boundary) (he : p.map Sum.inl = s(x.val, y.val)) :
    ∃ u v t : P.vertices, {u.val, v.val, t.val} ∈ P.faces ∧ s(u.val, v.val) = p ∧
      x = B.fanOldVertex h u ∧ y = B.fanOldVertex h v ∧ w = B.fanOldVertex h t := by
  rw [← he] at hb
  have hp := ((B.map_inl_mem_fanPolygon_boundary_iff h p).mp hb).2
  obtain ⟨u, v, t, rfl, ht⟩ := Polygon.exists_boundary_triple hp
  have hu : {u.val, v.val, t.val} ∈ P.faces := ht ▸ (Polygon.boundaryFace hp).property
  have hw : w = B.fanOldVertex h t := Subtype.ext
    (Polygon.tip_eq_of_boundary hf he.symm hb (B.fanOldVertex_face h hu))
  have hxy : s(x, y) = s(B.fanOldVertex h u, B.fanOldVertex h v) :=
    Sym2.map.injective Subtype.val_injective he.symm
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨u, v, t, hu, rfl, rfl, rfl, hw⟩
  · exact ⟨v, u, t, by rwa [Finset.insert_comm], Sym2.eq_swap, rfl, rfl, hw⟩

end FanCap.Base

namespace Core

variable {b n : ℕ} (C : Core b (n + 1))

theorem map_oldVertex_mem_cappedPolygon_boundary_iff (p : Sym2 (Vertex (n + 1))) :
    p.map C.oldVertex ∈ C.cappedPolygon.boundary ↔ p ∈ Set.range C.unitEdge := by
  have hf := C.finalBase.map_inl_mem_fanPolygon_boundary_iff
    C.finalBase_mem_fanPolygon_boundary (p.map Sum.inl)
  have hne : p.map Sum.inl ≠ s(C.finalBase.u, C.finalBase.v) ↔
      p ≠ C.activeEdge (Fin.last _) := by
    change p.map (Sum.inl : _ → C.initialCap.WithFan _) ≠
      (C.activeEdge (Fin.last _)).map Sum.inl ↔ _
    exact not_congr (Sym2.map.injective Sum.inl_injective).eq_iff
  rw [Sym2.map_map, hne,
    C.initialBase.map_inl_mem_fanPolygon_boundary_iff C.initialBase_mem_polygon_boundary,
    ← Finset.mem_coe (a := p), C.polygon_boundary, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hf
  refine hf.trans ⟨?_, ?_⟩
  · rintro ⟨hl, h₀, hu | he | he⟩
    · exact hu
    · exact (h₀ he).elim
    · exact (hl he).elim
  · rintro ⟨i, rfl⟩
    exact ⟨(C.activeEdge_ne_unitEdge _ i).symm, (C.activeEdge_ne_unitEdge 0 i).symm,
      .inl ⟨i, rfl⟩⟩

theorem map_inl_mem_cappedPolygon_boundary_iff
    (p : Sym2 (C.initialCap.WithFan (Vertex (n + 1)))) :
    p.map Sum.inl ∈ C.cappedPolygon.boundary ↔
      p ∈ C.initialBase.exposedSides ∨ ∃ i, (C.unitEdge i).map Sum.inl = p := by
  have hf := C.finalBase.map_inl_mem_fanPolygon_boundary_iff C.finalBase_mem_fanPolygon_boundary p
  constructor
  · intro hb
    rcases C.initialBase.fanPolygon_boundary_cases C.initialBase_mem_polygon_boundary
        (hf.mp hb).2 with he | ⟨q, _, rfl⟩
    · exact .inl he
    rw [Sym2.map_map] at hb
    obtain ⟨i, rfl⟩ := (C.map_oldVertex_mem_cappedPolygon_boundary_iff q).mp hb
    exact .inr ⟨i, rfl⟩
  · rintro (he | ⟨i, rfl⟩)
    · refine hf.mpr ⟨?_, C.initialBase.exposedSides_subset_boundary
        C.initialBase_mem_polygon_boundary he⟩
      rintro rfl
      exact C.initialBase.map_inl_notMem_exposedSides (C.activeEdge (Fin.last _)) he
    · rw [Sym2.map_map]
      exact (C.map_oldVertex_mem_cappedPolygon_boundary_iff _).mpr ⟨i, rfl⟩

theorem cappedPolygon_boundary :
    (C.cappedPolygon.boundary : Set (Sym2 C.CappedVertex)) =
      C.finalBase.exposedSides ∪ (Sym2.map Sum.inl '' C.initialBase.exposedSides ∪
        Set.range fun i => (C.unitEdge i).map C.oldVertex) := by
  ext e
  constructor
  · intro he
    rcases C.finalBase.fanPolygon_boundary_cases C.finalBase_mem_fanPolygon_boundary he with
      he | ⟨p, _, rfl⟩
    · exact .inl he
    rcases (C.map_inl_mem_cappedPolygon_boundary_iff p).mp he with hp | ⟨i, rfl⟩
    · exact .inr (.inl ⟨p, hp, rfl⟩)
    · exact .inr (.inr ⟨i, rfl⟩)
  · rintro (he | ⟨p, hp, rfl⟩ | ⟨i, rfl⟩)
    · exact C.finalBase.exposedSides_subset_boundary C.finalBase_mem_fanPolygon_boundary he
    · exact (C.map_inl_mem_cappedPolygon_boundary_iff p).mpr (.inl hp)
    · exact (C.map_oldVertex_mem_cappedPolygon_boundary_iff _).mpr ⟨i, rfl⟩

theorem cappedPolygon_coreFace_exposed (i : Fin (n + 1)) :
    (C.unitEdge i).map C.oldVertex ∈ C.cappedPolygon.boundary ∧
      (C.unitEdge i).map C.oldVertex ∈
        faceSides ((C.faceLabels i).map ⟨C.oldVertex, C.oldVertex_injective⟩) := by
  refine ⟨(C.map_oldVertex_mem_cappedPolygon_boundary_iff _).mpr ⟨i, rfl⟩, ?_⟩
  rw [faceSides_map]
  exact Finset.mem_map_of_mem _ ((C.mem_faceSides_faceLabels _ i).mpr (.inr (.inr rfl)))

theorem cappedPolygon_initialFace_exposed (i : Fin (C.initialCap.J - 1)) :
    (C.initialBase.rimEdge i).map Sum.inl ∈ C.cappedPolygon.boundary ∧
      ((C.initialBase.rimEdge i).map Sum.inl : Sym2 C.CappedVertex) ∈
        faceSides ((C.initialBase.fanFace i).map Function.Embedding.inl) := by
  refine ⟨(C.map_inl_mem_cappedPolygon_boundary_iff _).mpr (.inl (.inr ⟨i, rfl⟩)), ?_⟩
  rw [faceSides_map]
  exact Finset.mem_map_of_mem _ (C.initialBase.fanFace_exposed
    C.initialBase_mem_polygon_boundary i).2

theorem cappedPolygon_exposed (f : Finset C.CappedVertex) (hf : f ∈ C.cappedPolygon.faces) :
    ∃ e ∈ C.cappedPolygon.boundary, e ∈ faceSides f := by
  rcases (C.finalBase.mem_fanPolygon_faces_iff C.finalBase_mem_fanPolygon_boundary f).mp hf with
    ⟨i, rfl⟩ | hf
  · exact ⟨_, C.finalBase.fanFace_exposed C.finalBase_mem_fanPolygon_boundary i⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hf
  rcases (C.initialBase.mem_fanPolygon_faces_iff C.initialBase_mem_polygon_boundary g).mp hg with
    ⟨i, rfl⟩ | hg
  · exact ⟨_, C.cappedPolygon_initialFace_exposed i⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hg
  obtain ⟨i, rfl⟩ := (C.mem_polygon_faces_iff (Nat.succ_pos n) k).mp hk
  change ∃ e ∈ C.cappedPolygon.boundary,
    e ∈ faceSides (((C.faceLabels i).map Function.Embedding.inl).map Function.Embedding.inl)
  rw [Finset.map_map]
  exact ⟨_, C.cappedPolygon_coreFace_exposed i⟩

theorem cappedGraph_one_le_weight (e : Sym2 C.CappedVertex)
    (he : e ∈ C.cappedGraph.graph.edgeSet) : 1 ≤ C.cappedGraph.weight e :=
  C.finalBase.one_le_weight (C.initialBase.one_le_weight (fun p _ => C.one_le_weight p)) e he

variable {x y w : C.cappedPolygon.vertices}

theorem cappedPolygon_edge_ge_one (he : C.cappedPolygon.edgeGraph.Adj x y) :
    1 ≤ dist (C.cappedPlacement x) (C.cappedPlacement y) := by
  rw [C.cappedPolygon_realizesLengths x y he]
  exact C.cappedGraph_one_le_weight _ ((C.cappedPolygon_adj_iff x y).mp he)

theorem cappedPolygon_exposed_edge (hf : {x.val, y.val, w.val} ∈ C.cappedPolygon.faces)
    (hb : s(x.val, y.val) ∈ C.cappedPolygon.boundary) :
    let a := ∠ (C.cappedPlacement x) (C.cappedPlacement w) (C.cappedPlacement y)
    dist (C.cappedPlacement x) (C.cappedPlacement y) = 1 ∧ a < π / 2 ∧ sin a ≤ 1 / R b := by
  rcases C.finalBase.fanPolygon_boundary_cases C.finalBase_mem_fanPolygon_boundary hb with
    he | ⟨p, hp, he⟩
  · obtain ⟨hu, _, ha, hs⟩ := C.finalBase.fanPolygon_exposed_edge
      C.finalBase_mem_fanPolygon_boundary C.cappedPolygon_realizesLengths hf he
    exact ⟨hu, ha.2, hs⟩
  have hside := (C.map_inl_mem_cappedPolygon_boundary_iff p).mp (by rwa [he])
  obtain ⟨u, v, t, ht, rfl, rfl, rfl, rfl⟩ := C.finalBase.fanPolygon_old_boundary_triple
    C.finalBase_mem_fanPolygon_boundary hf hb he
  simp only [cappedPlacement_fanOldVertex]
  rcases hside with hnew | ⟨i, hi⟩
  · obtain ⟨hu, _, ha, hs⟩ := C.initialBase.fanPolygon_exposed_edge
      C.initialBase_mem_polygon_boundary C.initialFanPolygon_realizesLengths ht hnew
    exact ⟨hu, ha.2, hs⟩
  obtain ⟨a, c, d, hd, hac, rfl, rfl, rfl⟩ := C.initialBase.fanPolygon_old_boundary_triple
    C.initialBase_mem_polygon_boundary ht hp hi
  simp only [initialFanPlacement_fanOldVertex]
  refine ⟨?_, C.polygon_unit_angle (Nat.succ_pos n) hd hac⟩
  rw [C.polygon_realizesLengths _ a c (Polygon.edges_of_face hd).1, hac, C.weight_unit]

theorem cappedPolygon_unit (hb : s(x.val, y.val) ∈ C.cappedPolygon.boundary) :
    dist (C.cappedPlacement x) (C.cappedPlacement y) = 1 := by
  obtain ⟨t, ht⟩ := Polygon.exists_boundary_tip hb rfl
  have hf : {x.val, y.val, t.val} ∈ C.cappedPolygon.faces :=
    ht ▸ (Polygon.boundaryFace hb).property
  exact (C.cappedPolygon_exposed_edge hf hb).1

theorem cappedPolygon_testPlacement : C.cappedPolygon.TestPlacement b C.cappedPlacement where
  toLegalPlacement := C.cappedPolygon_legalPlacement
  count := C.card_cappedPolygon_vertices_lt.le
  exposed := C.cappedPolygon_exposed
  edge_ge_one _ _ he := C.cappedPolygon_edge_ge_one he
  unit _ _ hb := C.cappedPolygon_unit hb
  angle _ _ _ hf hb := (C.cappedPolygon_exposed_edge hf hb).2

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
