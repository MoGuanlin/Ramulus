module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonBoundaryNeighborhood

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading Filter Topology

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {f : P.faces} {x y : P.vertices → ℝ}

def faceBoundary (f : P.faces) : Set (P.vertices → ℝ) :=
  ⋃ e ∈ Geometry.faceSides f.val, P.simplex e.toFinset

def openFace (f : P.faces) : Set (P.vertices → ℝ) :=
  P.simplex f.val \ faceBoundary f

theorem mem_faceBoundary :
    x ∈ faceBoundary f ↔ ∃ e ∈ Geometry.faceSides f.val, x ∈ P.simplex e.toFinset := by
  simp only [faceBoundary, Set.mem_iUnion₂, exists_prop]

theorem faceBoundary_subset_face (f : P.faces) : faceBoundary f ⊆ P.simplex f.val :=
  Set.iUnion₂_subset fun _ he => edge_subset_face he

theorem isClosed_faceBoundary (f : P.faces) : IsClosed (faceBoundary f) :=
  isClosed_biUnion_finset fun _ _ => P.isClosed_simplex _

theorem openFace_subset_realization (f : P.faces) : openFace f ⊆ P.realization :=
  fun _ hx => face_subset_realization f hx.1

theorem mem_faceBoundary_iff (hx : x ∈ P.simplex f.val) :
    x ∈ faceBoundary f ↔ ∃ v : P.vertices, v.val ∈ f.val ∧ x v = 0 := by
  rw [mem_faceBoundary]
  constructor
  · rintro ⟨e, he, hs⟩
    have hlt : e.toFinset.card < f.val.card := by
      rw [Sym2.card_toFinset_of_not_isDiag e (Finset.mem_filter.mp he).2, card_face f.property]
      decide
    obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨a, mem_vertices.mpr ⟨_, f.property, ha⟩⟩, ha, hs.2.2 _ ha'⟩
  · rintro ⟨v, hv, hz⟩
    have hc : (f.val.erase v.val).card = 2 := by
      rw [Finset.card_erase_of_mem hv, card_face f.property]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc
    have hs := Finset.erase_subset v.val f.val
    rw [he, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs
    refine ⟨s(a, b), Geometry.mk_mem_faceSides.mpr ⟨hab, hs⟩, ?_⟩
    rw [Sym2.toFinset_mk_eq, ← he]
    refine ⟨hx.1, hx.2.1, fun w hw => ?_⟩
    by_cases h : w = v
    · exact h.symm ▸ hz
    · exact hx.2.2 w fun hw' => hw (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr h, hw'⟩)

theorem mem_openFace_iff :
    x ∈ openFace f ↔ x ∈ P.simplex f.val ∧ ∀ v : P.vertices, v.val ∈ f.val → 0 < x v := by
  constructor
  · intro hx
    exact ⟨hx.1, fun v hv => lt_of_le_of_ne (hx.1.1 v) fun h =>
      hx.2 ((mem_faceBoundary_iff hx.1).mpr ⟨v, hv, h.symm⟩)⟩
  · rintro ⟨hx, hp⟩
    refine ⟨hx, fun h => ?_⟩
    obtain ⟨v, hv, hz⟩ := (mem_faceBoundary_iff hx).mp h
    exact (hp v hv).ne' hz

theorem openFace_nonempty (f : P.faces) : (openFace f).Nonempty := by
  let w (a : ι) : ℝ := if a ∈ f.val then 1 / 3 else 0
  refine ⟨fun v => w v.val, mem_openFace_iff.mpr ⟨⟨fun v => ?_, ?_, fun v hv => by simp [w, hv]⟩,
    fun v hv => by norm_num [w, hv]⟩⟩
  · by_cases hv : v.val ∈ f.val <;> norm_num [w, hv]
  · have hs : f.val ⊆ P.vertices := fun _ ha => mem_vertices.mpr ⟨_, f.property, ha⟩
    rw [Finset.sum_coe_sort P.vertices w]
    unfold w
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs,
      Finset.sum_const, card_face f.property]
    norm_num

theorem openSegment_subset_openFace (hx : x ∈ openFace f) (hy : y ∈ P.simplex f.val) :
    openSegment ℝ x y ⊆ openFace f := by
  intro z hz
  refine mem_openFace_iff.mpr ⟨(P.convex_simplex _).openSegment_subset hx.1 hy hz, ?_⟩
  obtain ⟨a, b, ha, hb, _, rfl⟩ := hz
  exact fun v hv => add_pos_of_pos_of_nonneg (mul_pos ha ((mem_openFace_iff.mp hx).2 v hv))
    (mul_nonneg hb.le (hy.1 v))

theorem closure_openFace (f : P.faces) : closure (openFace f) = P.simplex f.val := by
  refine Set.Subset.antisymm (closure_minimal Set.sdiff_subset (P.isClosed_simplex _)) ?_
  obtain ⟨x, hx⟩ := openFace_nonempty f
  exact fun y hy => closure_mono (openSegment_subset_openFace hx hy)
    (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

theorem mem_simplex_iff_of_mem_openFace (hx : x ∈ openFace f) (s : Finset ι) :
    x ∈ P.simplex s ↔ f.val ⊆ s := by
  refine ⟨fun hs a ha => ?_, fun h => P.simplex_mono h hx.1⟩
  let v : P.vertices := ⟨a, mem_vertices.mpr ⟨_, f.property, ha⟩⟩
  exact of_not_not fun hn => ((mem_openFace_iff.mp hx).2 v ha).ne' (hs.2.2 v hn)

theorem mem_face_iff_of_mem_openFace (hx : x ∈ openFace f) (g : P.faces) :
    x ∈ P.simplex g.val ↔ g = f := by
  rw [mem_simplex_iff_of_mem_openFace hx]
  refine ⟨fun h => Subtype.ext (Finset.eq_of_subset_of_card_le h ?_).symm, ?_⟩
  · rw [card_face f.property, card_face g.property]
  · rintro rfl
    exact Finset.Subset.refl _

theorem notMem_edge_of_mem_openFace (hx : x ∈ openFace f) (e : Sym2 ι) :
    x ∉ P.simplex e.toFinset := by
  intro he
  have h := Finset.card_le_card ((mem_simplex_iff_of_mem_openFace hx _).mp he)
  rw [card_face f.property, Sym2.card_toFinset] at h
  split at h <;> contradiction

theorem face_mem_nhdsWithin_of_mem_openFace (hx : x ∈ openFace f) :
    P.simplex f.val ∈ 𝓝[P.realization] x := by
  apply mem_nhdsWithin_realization_of_faces
  intro g hg
  rw [(mem_face_iff_of_mem_openFace hx g).mp hg]

theorem openFace_mem_nhdsWithin (hx : x ∈ openFace f) :
    openFace f ∈ 𝓝[P.realization] x :=
  sdiff_mem (face_mem_nhdsWithin_of_mem_openFace hx)
    (mem_nhdsWithin_of_mem_nhds ((isClosed_faceBoundary f).isOpen_compl.mem_nhds hx.2))

theorem nhdsWithin_realization_eq_face (hx : x ∈ openFace f) :
    𝓝[P.realization] x = 𝓝[P.simplex f.val] x :=
  le_antisymm (nhdsWithin_le_of_mem (face_mem_nhdsWithin_of_mem_openFace hx))
    (nhdsWithin_mono _ (face_subset_realization f))

theorem Nondegenerate.develop_image_faceBoundary (hX : P.Nondegenerate X) (f : P.faces) :
    P.develop X '' faceBoundary f = frontier (P.develop X '' P.simplex f.val) := by
  obtain ⟨u, v, w, hf⟩ := exists_face_triple f
  have ht : {u.val, v.val, w.val} ∈ P.faces := hf ▸ f.property
  obtain ⟨huv, huw, hvw⟩ := Finset.card_triple_eq_three_iff.mp (card_face ht)
  have hn : side (X v) (X w) (X u) ≠ 0 := by
    rw [side_cycle]
    exact mt side_eq_zero_iff_collinear.mp (nondegenerate_iff.mp hX u v w ht)
  rw [faceBoundary, hf, Geometry.faceSides_triple huv huw hvw, Finset.set_biUnion_insert,
    Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
  simp only [Set.image_union, Sym2.toFinset_mk_eq, develop_image_pair, develop_image_triple,
    frontier_triangle_eq hn, Set.union_assoc]

theorem Nondegenerate.develop_image_openFace (hX : P.Nondegenerate X) (f : P.faces) :
    P.develop X '' openFace f = interior (P.develop X '' P.simplex f.val) := by
  rw [openFace, (injOn_develop_simplex (hX f)).image_sdiff_subset (faceBoundary_subset_face f),
    hX.develop_image_faceBoundary, self_sdiff_frontier]

theorem Nondegenerate.develop_mem_interior_iff (hX : P.Nondegenerate X)
    (hx : x ∈ P.simplex f.val) :
    P.develop X x ∈ interior (P.develop X '' P.simplex f.val) ↔ x ∈ openFace f := by
  rw [← hX.develop_image_openFace]
  exact (injOn_develop_simplex (hX f)).mem_image_iff Set.sdiff_subset hx

theorem Nondegenerate.map_develop_nhdsWithin_of_mem_openFace (hX : P.Nondegenerate X)
    (hx : x ∈ openFace f) :
    map (P.develop X) (𝓝[P.realization] x) = 𝓝 (P.develop X x) := by
  have hi := (hX.develop_mem_interior_iff hx.1).mpr hx
  rw [nhdsWithin_realization_eq_face hx, map_develop_nhdsWithin_simplex (hX f) hx.1,
    nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)]

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
