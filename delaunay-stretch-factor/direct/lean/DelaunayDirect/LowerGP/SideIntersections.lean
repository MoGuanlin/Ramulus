module

public import DelaunayDirect.LowerGP.SiteInjective

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {G A : Face D.Vertex} {x : Point}

theorem openSegment_eq_of_sym2_eq {a b c d : D.Vertex} (he : s(a, b) = s(c, d)) :
    openSegment ℝ (D.site a).point (D.site b).point =
      openSegment ℝ (D.site c).point (D.site d).point := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact openSegment_symm ..

theorem Built.sym2_eq_of_mem_hinge (B : Built h k D) {J : Hinge D.Vertex}
    (hj : J ∈ D.hinges) (hg : G = J.before ∨ G = J.after) :
    s(G.src, G.dst) = s(J.before.src, J.before.dst) := by
  rcases hg with rfl | rfl
  · rfl
  · have he := (B.ok.2.1 J hj).1
    exact Sym2.eq_iff.mpr (.inr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩)

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem mem_face_hull_iff_of_mem_segment (hg : G ∈ D.faceSides)
    (hx : x ∈ segment ℝ (D.site G.src).point (D.site G.dst).point)
    (i : Fin D.faces.length) :
    x ∈ ((D.faces.get i).map D.site).hull ↔
      ∃ A ∈ (D.faces.get i).sides, x ∈ segment ℝ (D.site A.src).point (D.site A.dst).point := by
  rw [← H.built.mem_frontier_face_hull_iff]
  exact ⟨fun hm => (mem_frontier_iff_notMem_interior hm).mpr fun hi =>
    H.face_interior_subset_offSides i hi G hg hx,
    fun hf => (Face.isCompact_hull _).isClosed.frontier_subset hf⟩

theorem mem_segment_iff_of_mem_boundary (hg : G ∈ D.boundary)
    (hx : x ∈ openSegment ℝ (D.site G.src).point (D.site G.dst).point)
    (ha : A ∈ D.faceSides) :
    x ∈ segment ℝ (D.site A.src).point (D.site A.dst).point ↔ A = G := by
  refine ⟨fun hy => ?_, fun e => e.symm ▸ openSegment_subset_segment ℝ _ _ hx⟩
  have hs := H.built.boundary_mem_faceSides hg
  rw [← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff] at hy
  rcases hy with rfl | rfl | hy
  · exact (H.site_notMem_openSegment hs A.src hx).elim
  · exact (H.site_notMem_openSegment hs A.dst hx).elim
  rcases H.built.mem_faceSides_iff.mp ha with hb | ⟨J, hj, hside⟩
  · by_contra hne
    exact Set.disjoint_left.mp (H.boundary_disjoint_openSegments hb hg hne) hy hx
  · rw [openSegment_eq_of_sym2_eq (H.built.sym2_eq_of_mem_hinge hj hside)] at hy
    have hf := H.boundary_segment_subset_frontier hg (openSegment_subset_segment ℝ _ _ hx)
    exact (hf.2 (H.hinge_openSegment_subset_interior_boundaryHull hj hy)).elim

theorem mem_face_hull_iff_of_mem_boundary (hg : G ∈ D.boundary)
    (hx : x ∈ openSegment ℝ (D.site G.src).point (D.site G.dst).point)
    (i : Fin D.faces.length) :
    x ∈ ((D.faces.get i).map D.site).hull ↔ G ∈ (D.faces.get i).sides := by
  have hs := openSegment_subset_segment ℝ _ _ hx
  rw [H.mem_face_hull_iff_of_mem_segment (H.built.boundary_mem_faceSides hg) hs]
  refine ⟨?_, fun hi => ⟨G, hi, hs⟩⟩
  rintro ⟨A, ha, hy⟩
  have hs' := mem_faceSides_of_mem_sides (D.faces.get_mem i) ha
  exact (H.mem_segment_iff_of_mem_boundary hg hx hs').mp hy ▸ ha

theorem boundary_incident_face (hg : G ∈ D.boundary) :
    ∃ i : Fin D.faces.length, G ∈ (D.faces.get i).sides ∧
      ∀ x ∈ openSegment ℝ (D.site G.src).point (D.site G.dst).point,
        ∀ j : Fin D.faces.length, x ∈ ((D.faces.get j).map D.site).hull ↔ j = i := by
  obtain ⟨i, hi, hu⟩ := H.existsUnique_face_index_of_mem_faceSides
    (H.built.boundary_mem_faceSides hg)
  refine ⟨i, hi, fun x hx j => ?_⟩
  rw [H.mem_face_hull_iff_of_mem_boundary hg hx]
  exact ⟨hu j, fun e => e.symm ▸ hi⟩

theorem existsUnique_face_of_mem_boundary (hg : G ∈ D.boundary)
    (hx : x ∈ openSegment ℝ (D.site G.src).point (D.site G.dst).point) :
    ∃! i : Fin D.faces.length, x ∈ ((D.faces.get i).map D.site).hull := by
  obtain ⟨i, _, hu⟩ := H.boundary_incident_face hg
  exact ⟨i, (hu x hx i).mpr rfl, fun j => (hu x hx j).mp⟩

theorem mem_segment_iff_of_mem_openSegment (hg : G ∈ D.faceSides)
    (hx : x ∈ openSegment ℝ (D.site G.src).point (D.site G.dst).point)
    (ha : A ∈ D.faceSides) :
    x ∈ segment ℝ (D.site A.src).point (D.site A.dst).point ↔
      s(G.src, G.dst) = s(A.src, A.dst) := by
  constructor
  · intro hy
    rcases H.built.mem_faceSides_iff.mp hg with hb | ⟨J, hj, hside⟩
    · rw [(H.mem_segment_iff_of_mem_boundary hb hx ha).mp hy]
    · have heq := H.built.sym2_eq_of_mem_hinge hj hside
      rw [openSegment_eq_of_sym2_eq heq] at hx
      have ha' := (H.mem_segment_iff_of_mem_hinge hj hx ha).mp hy
      exact heq.trans (H.built.sym2_eq_of_mem_hinge hj ha').symm
  · intro heq
    rw [openSegment_eq_of_sym2_eq heq] at hx
    exact openSegment_subset_segment ℝ _ _ hx

theorem sym2_eq_of_sbtw (hg : G ∈ D.faceSides) (ha : A ∈ D.faceSides)
    (hx : Sbtw ℝ (H.vertexEquiv G.src : Point) x (H.vertexEquiv G.dst : Point))
    (hy : Sbtw ℝ (H.vertexEquiv A.src : Point) x (H.vertexEquiv A.dst : Point)) :
    s(H.vertexEquiv G.src, H.vertexEquiv G.dst) =
      s(H.vertexEquiv A.src, H.vertexEquiv A.dst) := by
  have ho := mem_openSegment_of_ne_left_right hx.left_ne hx.right_ne hx.wbtw.mem_segment
  exact congrArg (Sym2.map H.vertexEquiv)
    ((H.mem_segment_iff_of_mem_openSegment hg ho ha).mp hy.wbtw.mem_segment)

def sideGraph : SimpleGraph D.sitePoints :=
  SimpleGraph.fromEdgeSet {e | ∃ G ∈ D.faceSides, e = s(H.vertexEquiv G.src, H.vertexEquiv G.dst)}

variable {p q : D.sitePoints}

theorem sideGraph_adj_iff :
    H.sideGraph.Adj p q ↔
      ∃ G ∈ D.faceSides, s(p, q) = s(H.vertexEquiv G.src, H.vertexEquiv G.dst) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨G, hg, heq⟩ := h
  rw [Ne, ← Sym2.mk_isDiag_iff, heq, Sym2.mk_isDiag_iff]
  exact (H.consecutive hg).1

theorem sideGraph_adj_of_mem_faceSides (hg : G ∈ D.faceSides) :
    H.sideGraph.Adj (H.vertexEquiv G.src) (H.vertexEquiv G.dst) :=
  H.sideGraph_adj_iff.mpr ⟨G, hg, rfl⟩

theorem sideGraph_clear (hpq : H.sideGraph.Adj p q) : Consecutive p q := by
  obtain ⟨G, hg, heq⟩ := H.sideGraph_adj_iff.mp hpq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H.consecutive hg
  · exact ⟨hpq.ne, fun z hz => (H.consecutive hg).2 z hz.symm⟩

theorem sideGraph_noncrossing (hpq : H.sideGraph.Adj p q) : Compatible H.sideGraph p q := by
  intro u v huv x hx hy
  obtain ⟨G, hg, eg⟩ := H.sideGraph_adj_iff.mp hpq
  obtain ⟨A, ha, ea⟩ := H.sideGraph_adj_iff.mp huv
  have swap {a b c d : D.sitePoints} (e : s(a, b) = s(c, d))
      (h : Sbtw ℝ (a : Point) x (b : Point)) : Sbtw ℝ (c : Point) x (d : Point) := by
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  exact eg.trans ((H.sym2_eq_of_sbtw hg ha (swap eg hx) (swap ea hy)).trans ea.symm)

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
