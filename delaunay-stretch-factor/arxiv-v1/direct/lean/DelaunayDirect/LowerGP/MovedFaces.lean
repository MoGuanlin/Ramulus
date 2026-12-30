module

public import DelaunayDirect.LowerGP.StrictCircles
public import DelaunayDirect.LowerGP.LiftLegality

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {x : D.Vertex → Point} {u v : D.Vertex} {i : Fin D.faces.length}
    {G : Face D.Vertex} {y : Point}

def OldEdge (D : RhombusSort S) (u v : D.Vertex) : Prop :=
  ∃ G ∈ D.faceSides, s(u, v) = s(G.src, G.dst)

theorem oldEdge_iff_exists_face (hne : u ≠ v) :
    D.OldEdge u v ↔ ∃ i, u ∈ D.faceVertices i ∧ v ∈ D.faceVertices i := by
  constructor
  · rintro ⟨G, hg, he⟩
    obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
    have hs : G.src ∈ D.faceVertices i := ⟨G, hi, rfl⟩
    have hd : G.dst ∈ D.faceVertices i :=
      (mem_incidentFaces_iff_of_mem_sides hi).mpr (.inr (.inl rfl))
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, hs, hd⟩
    · exact ⟨i, hd, hs⟩
  · rintro ⟨i, hu, hv⟩
    obtain ⟨G, hg, he⟩ := exists_side_of_mem_faceVertices hu hv hne
    exact ⟨G, mem_faceSides_of_mem_sides (D.faces.get_mem i) hg, he⟩

abbrev movedSites (D : RhombusSort S) (x : D.Vertex → Point) : Finset Point :=
  (Set.finite_range x).toFinset

def movedRegion (D : RhombusSort S) (x : D.Vertex → Point) : Set Point :=
  ⋃ i, (D.movedFace x i).hull

theorem mem_movedRegion_iff : y ∈ D.movedRegion x ↔ ∃ i, y ∈ (D.movedFace x i).hull :=
  mem_iUnion

theorem movedFaceSide_hull_subset_movedRegion (x : D.Vertex → Point) (hg : G ∈ D.faceSides) :
    (G.map (D.withPoints x)).hull ⊆ D.movedRegion x := by
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
  rw [Face.hull_map_eq_of_mem_sides hi]
  exact subset_iUnion (fun j => (D.movedFace x j).hull) i

namespace StrictCircles

variable (C : D.StrictCircles x) (B : Built h k D)

def vertexEquiv : D.Vertex ≃ D.movedSites x :=
  (Equiv.ofInjective x (C.injective B)).trans (Set.finite_range x).subtypeEquivToFinset

@[simp] theorem coe_vertexEquiv (u : D.Vertex) : (C.vertexEquiv B u : Point) = x u := rfl

theorem dist_vertexEquiv (u v : D.Vertex) :
    dist (C.vertexEquiv B u) (C.vertexEquiv B v) = dist (x u) (x v) := rfl

include C B

theorem card_movedSites : (D.movedSites x).card = Fintype.card D.Vertex :=
  (Fintype.card_coe _).symm.trans (Fintype.card_congr (C.vertexEquiv B).symm)

theorem four_le_card_movedSites : 4 ≤ (D.movedSites x).card := by
  rw [C.card_movedSites B, B.counts.1]
  exact B.four_le_boundary_length.trans (Nat.le_add_right ..)

abbrev uniqueLegalDelaunay (hp : GeneralPosition (D.movedSites x)) :
    Unique (LegalDelaunay (D.movedSites x)) :=
  LiftMinimum.uniqueLegalDelaunay hp (le_trans (by decide : 3 ≤ 4) (C.four_le_card_movedSites B))

theorem mem_corners_iff :
    C.vertexEquiv B u ∈ LiftMinimum.corners ((D.faces.get i).map (C.vertexEquiv B)) ↔
      u ∈ D.faceVertices i := by
  rw [LiftMinimum.mem_corners, mem_faceVertices_iff, mem_incidentFaces_iff]
  simp only [Face.map, Equiv.apply_eq_iff_eq]

theorem hull_map_vertexEquiv (i : Fin D.faces.length) :
    (((D.faces.get i).map (C.vertexEquiv B)).map LiftMinimum.site).hull =
      (D.movedFace x i).hull := rfl

theorem supported (i : Fin D.faces.length) :
    LiftMinimum.Supported ((D.faces.get i).map (C.vertexEquiv B)) := by
  refine ⟨C.clockwise i, ?_⟩
  intro p hp
  obtain ⟨u, rfl⟩ := (C.vertexEquiv B).surjective p
  exact C.heightPlane_lt_norm_sq (mt (C.mem_corners_iff B).mpr hp)

theorem supported_of_mem_faceSides (hg : G ∈ D.faceSides) :
    LiftMinimum.Supported (G.map (C.vertexEquiv B)) := by
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
  simp only [Face.sides, Multiset.mem_add, Multiset.mem_singleton] at hi
  rcases hi with (rfl | rfl) | rfl
  · exact C.supported B i
  · exact (C.supported B i).rot
  · exact (C.supported B i).rot.rot

theorem legal_adj_of_mem_faceSides (T : LegalDelaunay (D.movedSites x)) (hg : G ∈ D.faceSides) :
    T.graph.Adj (C.vertexEquiv B G.src) (C.vertexEquiv B G.dst) :=
  LiftMinimum.supportedGraph_le_legal_graph T (C.supported_of_mem_faceSides B hg).adj

theorem legal_adj_of_oldEdge (T : LegalDelaunay (D.movedSites x)) (he : D.OldEdge u v) :
    T.graph.Adj (C.vertexEquiv B u) (C.vertexEquiv B v) := by
  obtain ⟨G, hg, heq⟩ := he
  exact (T.graph.adj_congr_of_sym2 (congrArg (Sym2.map (C.vertexEquiv B)) heq)).mpr
    (C.legal_adj_of_mem_faceSides B T hg)

variable {T : LegalDelaunay (D.movedSites x)}

theorem mem_movedFace_hull_iff_of_legal_adj
    (huv : T.graph.Adj (C.vertexEquiv B u) (C.vertexEquiv B v))
    (hy : y ∈ openSegment ℝ (x u) (x v)) :
    y ∈ (D.movedFace x i).hull ↔ u ∈ D.faceVertices i ∧ v ∈ D.faceVertices i := by
  have hs : Sbtw ℝ (x u) y (x v) := by
    rw [sbtw_iff_mem_image_Ioo_and_ne, ← openSegment_eq_image_lineMap]
    exact ⟨hy, Subtype.val_injective.ne huv.ne⟩
  rw [← C.hull_map_vertexEquiv B, (C.supported B i).mem_hull_iff_of_legal_adj huv hs,
    C.mem_corners_iff B, C.mem_corners_iff B]

theorem mem_movedRegion_iff_of_legal_adj
    (huv : T.graph.Adj (C.vertexEquiv B u) (C.vertexEquiv B v))
    (hy : y ∈ openSegment ℝ (x u) (x v)) :
    y ∈ D.movedRegion x ↔ D.OldEdge u v := by
  rw [mem_movedRegion_iff, oldEdge_iff_exists_face ((C.vertexEquiv B).injective.ne_iff.mp huv.ne)]
  exact exists_congr fun _ => C.mem_movedFace_hull_iff_of_legal_adj B huv hy

theorem midpoint_mem_movedRegion_iff
    (huv : T.graph.Adj (C.vertexEquiv B u) (C.vertexEquiv B v)) :
    midpoint ℝ (x u) (x v) ∈ D.movedRegion x ↔ D.OldEdge u v :=
  C.mem_movedRegion_iff_of_legal_adj B huv (midpoint_mem_openSegment ..)

end StrictCircles

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

theorem sideGraph_adj_iff_oldEdge :
    H.sideGraph.Adj (H.vertexEquiv u) (H.vertexEquiv v) ↔ D.OldEdge u v := by
  simp only [H.sideGraph_adj_iff, OldEdge, Sym2.eq_iff, Equiv.apply_eq_iff_eq]

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
