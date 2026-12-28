module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonFaceNeighborhood

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open Filter Topology

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {f : P.faces} {d : P.dual.Dart} {e : Sym2 ι} {x : P.vertices → ℝ}

def boundaryRegion (P : Polygon ι) : Set (P.vertices → ℝ) :=
  ⋃ e ∈ P.boundary, P.simplex e.toFinset

theorem mem_boundaryRegion :
    x ∈ P.boundaryRegion ↔ ∃ e ∈ P.boundary, x ∈ P.simplex e.toFinset := by
  simp only [boundaryRegion, Set.mem_iUnion₂, exists_prop]

theorem isCompact_boundaryRegion (P : Polygon ι) : IsCompact P.boundaryRegion :=
  P.boundary.isCompact_biUnion fun _ _ => P.isCompact_simplex _

theorem isClosed_boundaryRegion (P : Polygon ι) : IsClosed P.boundaryRegion :=
  P.isCompact_boundaryRegion.isClosed

@[simp] theorem vertex_mem_boundaryRegion (v : P.vertices) : P.vertex v ∈ P.boundaryRegion := by
  obtain ⟨a, ha⟩ := on_boundary v.property
  exact mem_boundaryRegion.mpr ⟨_, ha, vertex_mem_simplex.mpr (by simp)⟩

theorem mem_edge_iff_of_mem_openEdge (he : e ∈ P.edges) (hx : x ∈ P.openEdge e)
    (e' : Sym2 ι) : x ∈ P.simplex e'.toFinset ↔ e' = e := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ hx.1⟩
  obtain ⟨a, b⟩ := e
  obtain ⟨hne, ha, hb⟩ := Geometry.mk_mem_faceSides.mp
    ((mem_simplex_iff_of_mem_openEdge he hx _).mp h)
  exact Sym2.eq_of_ne_mem hne (Sym2.mem_toFinset.mp ha) (Sym2.mem_toFinset.mp hb)
    (Sym2.mem_mk_left ..) (Sym2.mem_mk_right ..)

theorem mem_boundaryRegion_iff_of_mem_openEdge (he : e ∈ P.edges) (hx : x ∈ P.openEdge e) :
    x ∈ P.boundaryRegion ↔ e ∈ P.boundary := by
  simp only [mem_boundaryRegion, mem_edge_iff_of_mem_openEdge he hx, exists_eq_right]

theorem mem_boundaryRegion_iff :
    x ∈ P.boundaryRegion ↔ x ∈ Set.range P.vertex ∨ ∃! e, e ∈ P.boundary ∧ x ∈ P.openEdge e := by
  constructor
  · intro hx
    by_cases hv : x ∈ Set.range P.vertex
    · exact .inl hv
    obtain ⟨e, he, hs⟩ := mem_boundaryRegion.mp hx
    have hm : x ∈ P.openEdge e := ⟨hs, hv⟩
    exact .inr ⟨e, ⟨he, hm⟩, fun e' h =>
      (mem_edge_iff_of_mem_openEdge (P.boundary_subset_edges he) hm e').mp h.2.1⟩
  · rintro (⟨v, rfl⟩ | ⟨e, ⟨he, hx⟩, _⟩)
    · exact vertex_mem_boundaryRegion v
    · exact mem_boundaryRegion.mpr ⟨e, he, hx.1⟩

def interiorRegion (P : Polygon ι) : Set (P.vertices → ℝ) :=
  P.realization \ P.boundaryRegion

theorem interiorRegion_subset_realization (P : Polygon ι) : P.interiorRegion ⊆ P.realization :=
  Set.sdiff_subset

theorem notMem_range_vertex_of_mem_interiorRegion (hx : x ∈ P.interiorRegion) :
    x ∉ Set.range P.vertex :=
  fun hv => hx.2 (mem_boundaryRegion_iff.mpr (.inl hv))

theorem interiorRegion_mem_nhdsWithin (hx : x ∈ P.interiorRegion) :
    P.interiorRegion ∈ 𝓝[P.realization] x :=
  sdiff_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (P.isClosed_boundaryRegion.isOpen_compl.mem_nhds hx.2))

theorem nhdsWithin_realization_eq_interiorRegion (hx : x ∈ P.interiorRegion) :
    𝓝[P.realization] x = 𝓝[P.interiorRegion] x :=
  le_antisymm (nhdsWithin_le_of_mem (interiorRegion_mem_nhdsWithin hx))
    (nhdsWithin_mono _ P.interiorRegion_subset_realization)

theorem openFace_subset_interiorRegion (f : P.faces) : openFace f ⊆ P.interiorRegion := by
  refine fun _ hx => ⟨openFace_subset_realization f hx, fun hb => ?_⟩
  obtain ⟨e, _, he⟩ := mem_boundaryRegion.mp hb
  exact notMem_edge_of_mem_openFace hx e he

theorem openHinge_subset_interiorRegion (d : P.dual.Dart) : openHinge d ⊆ P.interiorRegion := by
  intro x hx
  refine ⟨edge_subset_realization (hinge_mem_edges d) hx.1, ?_⟩
  rw [mem_boundaryRegion_iff_of_mem_openEdge (hinge_mem_edges d) hx]
  exact fun hb => Finset.disjoint_left.mp P.disjoint_boundary_hinges hb
    (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).property

theorem closure_interiorRegion (P : Polygon ι) : closure P.interiorRegion = P.realization := by
  refine Set.Subset.antisymm
    (closure_minimal P.interiorRegion_subset_realization P.isClosed_realization) ?_
  intro x hx
  obtain ⟨f, hf⟩ := mem_realization.mp hx
  rw [← closure_openFace] at hf
  exact closure_mono (openFace_subset_interiorRegion f) hf

theorem exists_dart_of_mem_hinges (he : e ∈ P.hinges) :
    ∃ d : P.dual.Dart, (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = e := by
  obtain ⟨⟨⟨f, g⟩, h⟩, heq⟩ := P.dualEdgeEquiv.surjective ⟨e, he⟩
  exact ⟨⟨(f, g), h⟩, congrArg Subtype.val heq⟩

theorem mem_interiorRegion_iff :
    x ∈ P.interiorRegion ↔ (∃ f : P.faces, x ∈ openFace f) ∨
      ∃ d : P.dual.Dart, x ∈ openHinge d := by
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := mem_realization.mp hx.1
    by_cases hb : x ∈ faceBoundary f
    · obtain ⟨e, he, hs⟩ := mem_faceBoundary.mp hb
      have hm : e ∈ P.edges := Finset.mem_biUnion.mpr ⟨_, f.property, he⟩
      rw [edges_eq_boundary_union_hinges, Finset.mem_union] at hm
      have hh := hm.resolve_left fun h => hx.2 (mem_boundaryRegion.mpr ⟨e, h, hs⟩)
      obtain ⟨d, hd⟩ := exists_dart_of_mem_hinges hh
      refine .inr ⟨d, ?_, notMem_range_vertex_of_mem_interiorRegion hx⟩
      rwa [closedHinge, hd]
    · exact .inl ⟨f, hf, hb⟩
  · rintro (⟨f, hf⟩ | ⟨d, hd⟩)
    · exact openFace_subset_interiorRegion f hf
    · exact openHinge_subset_interiorRegion d hd

theorem notMem_openHinge_of_mem_openFace (hx : x ∈ openFace f) (d : P.dual.Dart) :
    x ∉ openHinge d := fun h => notMem_edge_of_mem_openFace hx _ h.1

theorem Nondegenerate.map_develop_nhdsWithin_of_mem_interiorRegion (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hx : x ∈ P.interiorRegion) :
    map (P.develop X) (𝓝[P.realization] x) = 𝓝 (P.develop X x) := by
  rcases mem_interiorRegion_iff.mp hx with ⟨f, hf⟩ | ⟨d, hd⟩
  · exact hX.map_develop_nhdsWithin_of_mem_openFace hf
  · exact hX.map_develop_nhdsWithin_of_mem_openHinge ho hd

theorem Nondegenerate.exists_injOn_develop_nhds (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) (hx : x ∈ P.interiorRegion) :
    ∃ S ∈ 𝓝[P.realization] x, Set.InjOn (P.develop X) S := by
  rcases mem_interiorRegion_iff.mp hx with ⟨f, hf⟩ | ⟨d, hd⟩
  · exact ⟨_, face_mem_nhdsWithin_of_mem_openFace hf, injOn_develop_simplex (hX f)⟩
  · exact ⟨_, hingePair_mem_nhdsWithin hd, hX.injOn_develop_hingePair ho d⟩

theorem Nondegenerate.isLocalHomeomorph_develop_interiorRegion (hX : P.Nondegenerate X)
    (ho : P.OppositeTips X) : IsLocalHomeomorph (P.interiorRegion.domRestrict (P.develop X)) := by
  have hopen : IsOpenMap (P.interiorRegion.domRestrict (P.develop X)) := by
    apply IsOpenMap.of_nhds_le
    rintro ⟨y, hy⟩
    have h := hX.map_develop_nhdsWithin_of_mem_interiorRegion ho hy
    rw [nhdsWithin_realization_eq_interiorRegion hy, nhdsWithin_eq_map_subtypeVal hy, map_map] at h
    exact h.ge
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  rintro ⟨y, hy⟩
  obtain ⟨S, hS, hi⟩ := hX.exists_injOn_develop_nhds ho hy
  obtain ⟨U, hU, hyU, hs⟩ := mem_nhdsWithin.mp hS
  have hu : IsOpen ((Subtype.val : P.interiorRegion → _) ⁻¹' U) :=
    hU.preimage continuous_subtypeVal
  refine ⟨_, hu.mem_nhds hyU, .of_continuous_injective_isOpenMap
    ((P.develop X).continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    ?_ (hopen.domRestrict hu)⟩
  intro u v huv
  exact Subtype.ext (Subtype.ext (hi (hs ⟨u.property, u.val.property.1⟩)
    (hs ⟨v.property, v.val.property.1⟩) huv))

theorem exists_ball_lift_interiorRegion (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (hx : x ∈ P.interiorRegion) :
    ∃ U ∈ 𝓝[P.realization] x, U ⊆ P.interiorRegion ∧
      ∃ r : ℝ, ∃ hr : 0 < r, Set.BijOn (P.develop X) U (Metric.ball (P.develop X x) r) ∧
        ∃! δ : Metric.ball (P.develop X x) r → P.vertices → ℝ,
          Continuous δ ∧ δ ⟨P.develop X x, Metric.mem_ball_self hr⟩ = x ∧
            ∀ Z, δ Z ∈ U ∧ P.develop X (δ Z) = Z.val := by
  let a : P.interiorRegion := ⟨x, hx⟩
  have hl := hX.isLocalHomeomorph_develop_interiorRegion ho
  let g := hl.localInverseAt a
  let G := Subtype.val ∘ g
  have hs : P.develop X x ∈ g.source := hl.apply_self_mem_localInverseAt_source
  have hcenter : g (P.develop X x) = a := hl.localInverseAt_apply_self
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (g.open_source.mem_nhds hs)
  let B := Metric.ball (P.develop X x) r
  have hleft : Set.LeftInvOn (P.develop X) G B :=
    fun _ hz => hl.apply_localInverseAt_of_mem (x := a) (hb hz)
  have hright : Set.LeftInvOn G (P.develop X) (G '' B) := hleft.rightInvOn_image
  have hbij := hright.injOn.bijOn_image
  rw [hleft.image_image] at hbij
  refine ⟨G '' B, ?_, ?_, r, hr, hbij, B.domRestrict G, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h := g.image_mem_nhds hs (Metric.ball_mem_nhds _ hr)
    rw [hcenter] at h
    rw [nhdsWithin_realization_eq_interiorRegion hx, Set.image_comp]
    exact mem_nhds_subtype_iff_nhdsWithin.mp h
  · rintro _ ⟨Z, _, rfl⟩
    exact (g Z).property
  · exact continuous_subtypeVal.comp (g.continuousOn.mono hb).domRestrict
  · exact congrArg Subtype.val hcenter
  · exact fun Z => ⟨Set.mem_image_of_mem G Z.property, hleft Z.property⟩
  · intro η hη
    funext Z
    exact hbij.injOn (hη.2.2 Z).1 (Set.mem_image_of_mem G Z.property)
      ((hη.2.2 Z).2.trans (hleft Z.property).symm)

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
