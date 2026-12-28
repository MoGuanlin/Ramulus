module

public import DelaunayDirect.WeakPrice.Bridge.CappedMarks
public import DelaunayDirect.WeakPrice.Bridge.CappedTestPlacement

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open AffineMap Polygon

namespace Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {e : Sym2 ι}

theorem isExtreme_edge_realization (he : e ∈ P.edges) :
    IsExtreme ℝ P.realization (P.simplex e.toFinset) := by
  have h : P.realization ⊆ P.simplex P.vertices := by
    intro x hx
    obtain ⟨f, hf⟩ := mem_realization.mp hx
    exact P.simplex_mono (fun v hv => mem_vertices.mpr ⟨_, f.property, hv⟩) hf
  have hs := edge_subset_realization he
  exact (isExtreme_simplex (hs.trans h)).mono h hs

theorem edge_eq_of_lineMap_mem_simplex (he : e ∈ P.edges) {u v : P.vertices}
    (huv : u.val ≠ v.val) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hm : lineMap (P.vertex u) (P.vertex v) t ∈ P.simplex e.toFinset) :
    e = s(u.val, v.val) := by
  have hs := isExtreme_edge_realization he
  have h := lineMap_mem_openSegment ℝ (P.vertex u) (P.vertex v) ht
  have hu := vertex_mem_realization u
  have hv := vertex_mem_realization v
  exact (Sym2.mem_and_mem_iff huv).mp
    ⟨Sym2.mem_toFinset.mp (vertex_mem_simplex.mp (hs.left_mem_of_mem_openSegment hu hv hm h)),
     Sym2.mem_toFinset.mp (vertex_mem_simplex.mp (hs.right_mem_of_mem_openSegment hu hv hm h))⟩

end Polygon

namespace FanCap.Base

variable {b : ℕ} {X M : Type} {F : FanCap b} {G : WeightedGraph X} (B : F.Base G)
    (v : X → M)

def sideMarks (e : Sym2 (F.WithFan X)) : Set (F.WithMarks M) :=
  {p | (∃ x ∈ e, p = F.vertexMark v x) ∨ ∃ i z, e = B.spokeEdge i ∧ p = .inr (i, z)}

theorem mem_sideMarks_firstSpoke {p : F.WithMarks M}
    (hp : p ∈ B.sideMarks v (B.spokeEdge F.firstRimIndex)) :
    p = .inl (v B.u) ∨ ∃ z, p = .inr (F.firstRimIndex, z) := by
  rcases hp with ⟨x, hx, rfl⟩ | ⟨i, z, he, rfl⟩
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  · obtain rfl := B.spokeEdge_injective he
    exact .inr ⟨z, rfl⟩

theorem mem_sideMarks_rimEdge {p : F.WithMarks M} {i : Fin (F.J - 1)}
    (hp : p ∈ B.sideMarks v (B.rimEdge i)) :
    p = F.vertexMark v (B.nextRim i) ∨ p = F.vertexMark v (.inr i) := by
  rcases hp with ⟨x, hx, rfl⟩ | ⟨j, _, he, _⟩
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · exact (B.spokeEdge_ne_rimEdge j i he.symm).elim

theorem wall_of_mem_sideMarks {base : unitInterval → M} {retained : M → M → Prop}
    (h₀ : v B.u = base 0) (h₁ : v B.v = base 1) (hv : ∀ x, retained (v x) (v x))
    {e : Sym2 (F.WithFan X)} (he : e ∈ B.exposedSides) {p q : F.WithMarks M}
    (hp : p ∈ B.sideMarks v e) (hq : q ∈ B.sideMarks v e) :
    F.wall base retained p q := by
  rcases he with rfl | ⟨i, rfl⟩
  · rcases B.mem_sideMarks_firstSpoke v hp with rfl | ⟨z, rfl⟩ <;>
      rcases B.mem_sideMarks_firstSpoke v hq with rfl | ⟨w, rfl⟩
    · exact hv _
    · exact .inl ⟨h₀, rfl⟩
    · exact .inl ⟨h₀, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  have hp' := B.mem_sideMarks_rimEdge v hp
  have hq' := B.mem_sideMarks_rimEdge v hq
  rcases F.rimIndex_cases i with ⟨j, hij⟩ | rfl
  · rw [B.nextRim_of_succ hij] at hp' hq'
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact .inr ⟨rfl, rfl, .inl rfl⟩
    · exact .inr ⟨rfl, rfl, .inr (.inr hij)⟩
    · exact .inr ⟨rfl, rfl, .inr (.inl hij)⟩
    · exact .inr ⟨rfl, rfl, .inl rfl⟩
  · rw [B.nextRim_last] at hp' hq'
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact hv _
    · exact .inr ⟨h₁, F.lastRimIndex_spec, rfl⟩
    · exact .inr ⟨h₁, F.lastRimIndex_spec, rfl⟩
    · exact .inr ⟨rfl, rfl, .inl rfl⟩

theorem map_inl_ne_spokeEdge (d : Sym2 X) (i : Fin (F.J - 1)) :
    d.map Sum.inl ≠ B.spokeEdge i := by
  obtain ⟨x, y⟩ := d
  simp [spokeEdge]

theorem spokeEdge_mem_exposedSides_iff (i : Fin (F.J - 1)) :
    B.spokeEdge i ∈ B.exposedSides ↔ i = F.firstRimIndex := by
  refine ⟨?_, fun h => .inl (congrArg B.spokeEdge h)⟩
  rintro (h | ⟨j, hj⟩)
  · exact B.spokeEdge_injective h
  · exact (B.spokeEdge_ne_rimEdge i j hj.symm).elim

end FanCap.Base

namespace Core

variable {b n : ℕ} (C : Core b (n + 1)) {p q : C.CappedMark} {e : Sym2 C.CappedVertex}

@[simp] theorem cappedPolygonMark_cappedMark_mem_side (x : C.CappedVertex) :
    C.cappedPolygonMark (C.cappedMark x) ∈ C.cappedPolygon.simplex e.toFinset ↔ x ∈ e := by
  rw [cappedPolygonMark_cappedMark, vertex_mem_simplex, cappedPolygonVertex_val, Sym2.mem_toFinset]

theorem cappedPolygonMark_boundary_cases (he : e ∈ C.cappedPolygon.boundary)
    (hp : C.cappedPolygonMark p ∈ C.cappedPolygon.simplex e.toFinset) :
    (∃ x ∈ e, p = C.cappedMark x) ∨
    (e = (C.initialBase.spokeEdge C.initialCap.firstRimIndex).map Sum.inl ∧
      ∃ z : Set.Ioc (0 : ℝ) 1, z.val < 1 ∧ p = .inl (.inr (C.initialCap.firstRimIndex, z))) ∨
    (e = C.finalBase.spokeEdge C.finalCap.firstRimIndex ∧
      ∃ z : Set.Ioc (0 : ℝ) 1, z.val < 1 ∧ p = .inr (C.finalCap.firstRimIndex, z)) := by
  have hedge := C.cappedPolygon.boundary_subset_edges he
  rcases p with ((x | ⟨j, z⟩) | ⟨i, z⟩) | ⟨i, z⟩
  · exact .inl ⟨_, (C.cappedPolygonMark_cappedMark_mem_side (C.oldVertex x)).mp hp, rfl⟩
  · rw [← C.mark_interior j z, C.cappedPolygonMark_mark] at hp
    have h : e = (C.activeEdge j).map C.oldVertex :=
      edge_eq_of_lineMap_mem_simplex hedge (C.oldVertex_injective.ne (C.adj_active j).ne)
        z.property hp
    rw [h, C.map_oldVertex_mem_cappedPolygon_boundary_iff] at he
    obtain ⟨i, hi⟩ := he
    exact (C.activeEdge_ne_unitEdge j i hi.symm).elim
  · rcases z.property.2.eq_or_lt with hz | hz
    · obtain rfl : z = ⟨1, zero_lt_one, le_rfl⟩ := Subtype.ext hz
      exact .inl ⟨_, (C.cappedPolygonMark_cappedMark_mem_side (.inl (.inr i))).mp hp, rfl⟩
    rw [C.cappedPolygonMark_inl_inr] at hp
    have h : e = (C.initialBase.spokeEdge i).map Sum.inl :=
      edge_eq_of_lineMap_mem_simplex hedge (by simp [oldVertex]) ⟨z.property.1, hz⟩ hp
    rw [h, C.map_inl_mem_cappedPolygon_boundary_iff] at he
    rcases he with he | ⟨k, hk⟩
    · obtain rfl := (C.initialBase.spokeEdge_mem_exposedSides_iff i).mp he
      exact .inr (.inl ⟨h, z, hz, rfl⟩)
    · exact (C.initialBase.map_inl_ne_spokeEdge _ _ hk).elim
  · rcases z.property.2.eq_or_lt with hz | hz
    · obtain rfl : z = ⟨1, zero_lt_one, le_rfl⟩ := Subtype.ext hz
      exact .inl ⟨_, (C.cappedPolygonMark_cappedMark_mem_side (.inr i)).mp hp, rfl⟩
    rw [C.cappedPolygonMark_inr] at hp
    have h : e = C.finalBase.spokeEdge i :=
      edge_eq_of_lineMap_mem_simplex hedge (by simp) ⟨z.property.1, hz⟩ hp
    rw [h, C.finalBase.spokeEdge_mem_fanPolygon_boundary_iff
      C.finalBase_mem_fanPolygon_boundary] at he
    subst i
    exact .inr (.inr ⟨h, z, hz, rfl⟩)

theorem mem_final_sideMarks (he : e ∈ C.finalBase.exposedSides)
    (hp : C.cappedPolygonMark p ∈ C.cappedPolygon.simplex e.toFinset) :
    p ∈ C.finalBase.sideMarks (C.initialCap.vertexMark Sum.inl) e := by
  have hb := C.finalBase.exposedSides_subset_boundary C.finalBase_mem_fanPolygon_boundary he
  rcases C.cappedPolygonMark_boundary_cases hb hp with hv | ⟨rfl, _⟩ | ⟨rfl, z, _, rfl⟩
  · exact .inl hv
  · exact (C.finalBase.map_inl_notMem_exposedSides _ he).elim
  · exact .inr ⟨_, z, rfl, rfl⟩

theorem mem_initial_sideMarks {d : Sym2 (C.initialCap.WithFan (Vertex (n + 1)))}
    (he : d ∈ C.initialBase.exposedSides)
    (hp : C.cappedPolygonMark p ∈ C.cappedPolygon.simplex (d.map Sum.inl).toFinset) :
    ∃ r ∈ C.initialBase.sideMarks (Sum.inl : _ → Mark (n + 1)) d, p = .inl r := by
  have hb := (C.map_inl_mem_cappedPolygon_boundary_iff d).mpr (.inl he)
  rcases C.cappedPolygonMark_boundary_cases hb hp with ⟨x, hx, rfl⟩ | ⟨h, z, _, rfl⟩ | ⟨h, _⟩
  · obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
    exact ⟨_, .inl ⟨y, hy, rfl⟩, rfl⟩
  · exact ⟨_, .inr ⟨_, z, Sym2.map.injective Sum.inl_injective h, rfl⟩, rfl⟩
  · exact (C.finalBase.map_inl_ne_spokeEdge _ _ h).elim

theorem cappedPolygonMark_mem_unitEdge {i : Fin (n + 1)}
    (hp : C.cappedPolygonMark p ∈ C.cappedPolygon.simplex
      ((C.unitEdge i).map C.oldVertex).toFinset) :
    ∃ x ∈ C.unitEdge i, p = C.cappedMark (C.oldVertex x) := by
  have hb := (C.map_oldVertex_mem_cappedPolygon_boundary_iff (C.unitEdge i)).mpr ⟨i, rfl⟩
  rcases C.cappedPolygonMark_boundary_cases hb hp with ⟨x, hx, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
    exact ⟨_, hy, rfl⟩
  · exact (C.initialBase.map_inl_ne_spokeEdge (C.unitEdge i) _
      (Sym2.map.injective Sum.inl_injective h)).elim
  · exact (C.finalBase.map_inl_ne_spokeEdge ((C.unitEdge i).map Sum.inl) _ h).elim

theorem cappedWall_of_mem_boundary_edge (he : e ∈ C.cappedPolygon.boundary)
    (hp : C.cappedPolygonMark p ∈ C.cappedPolygon.simplex e.toFinset)
    (hq : C.cappedPolygonMark q ∈ C.cappedPolygon.simplex e.toFinset) : C.cappedWall p q := by
  rw [← Finset.mem_coe, C.cappedPolygon_boundary] at he
  rcases he with he | ⟨d, hd, rfl⟩ | ⟨i, rfl⟩
  · refine C.finalBase.wall_of_mem_sideMarks (C.initialCap.vertexMark Sum.inl)
      ?_ ?_ ?_ he (C.mem_final_sideMarks he hp) (C.mem_final_sideMarks he hq)
    · exact congrArg Sum.inl (C.mark_zero _).symm
    · exact congrArg Sum.inl (C.mark_one _).symm
    · rintro (x | i)
      · exact .inl rfl
      · exact .inr ⟨rfl, rfl, .inl rfl⟩
  · obtain ⟨r, hr, rfl⟩ := C.mem_initial_sideMarks hd hp
    obtain ⟨s, hs, rfl⟩ := C.mem_initial_sideMarks hd hq
    exact C.initialBase.wall_of_mem_sideMarks Sum.inl (C.mark_zero 0).symm (C.mark_one 0).symm
      (fun _ => .inl rfl) hd hr hs
  · obtain ⟨x, hx, rfl⟩ := C.cappedPolygonMark_mem_unitEdge hp
    obtain ⟨y, hy, rfl⟩ := C.cappedPolygonMark_mem_unitEdge hq
    by_cases h : x = y
    · exact .inl h
    · exact .inr ⟨i, ((Sym2.mem_and_mem_iff h).mp ⟨hx, hy⟩).symm⟩

theorem cappedPolygonMark_mem_interiorRegion_of_not_cappedWall (hp : ¬ C.cappedWall p p) :
    C.cappedPolygonMark p ∈ C.cappedPolygon.interiorRegion := by
  refine ⟨C.cappedPolygonMark_mem_realization p, fun h => ?_⟩
  obtain ⟨_, he, hm⟩ := mem_boundaryRegion.mp h
  exact hp (C.cappedWall_of_mem_boundary_edge he hm hm)

theorem openSegment_cappedPolygonMark_subset_interiorRegion {D : ℝ}
    (h : C.cappedFaces.leg p q D) (hc : ¬ C.cappedWall p q) :
    openSegment ℝ (C.cappedPolygonMark p) (C.cappedPolygonMark q) ⊆
      C.cappedPolygon.interiorRegion := by
  obtain ⟨f, hp, hq⟩ := C.cappedLeg_common_face h
  intro z hz
  refine ⟨face_subset_realization f ((C.cappedPolygon.convex_simplex _).openSegment_subset hp hq hz),
    fun hb => ?_⟩
  obtain ⟨e, he, hm⟩ := mem_boundaryRegion.mp hb
  have hs := isExtreme_edge_realization (C.cappedPolygon.boundary_subset_edges he)
  have hu := C.cappedPolygonMark_mem_realization p
  have hv := C.cappedPolygonMark_mem_realization q
  exact hc (C.cappedWall_of_mem_boundary_edge he (hs.left_mem_of_mem_openSegment hu hv hm hz)
    (hs.right_mem_of_mem_openSegment hu hv hm hz))

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
