import DelaunayDirect.Basic.GeneralPosition
import DelaunayDirect.GPMotion.CyclicAngles

namespace DelaunayDirect.GPMotion

open LiftPlane

variable {S : Finset Pt} {T : Triangle} {L : LiftPlane}

theorem mem_triangles_of_contacts_eq_vertices (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S) (he : L.contacts S = (T.vertices : Set Pt)) :
    T ∈ D.triangles := by
  obtain ⟨U, hU⟩ := (restrictToPolygon D hL).nonempty
  obtain ⟨hu, hsub⟩ := mem_polygonTriangles.mp hU
  rw [he] at hsub
  have h := Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hsub)
    (by rw [T.card_vertices, U.card_vertices])
  exact triangle_eq_of_vertices_eq h ▸ hu

theorem mem_triangles_of_strict_empty_disk (D : DelaunayTriangulation S)
    (hv : T.vertices ⊆ S)
    (hs : ∀ p ∈ S, p ∉ T.vertices → T.circumdisk.radius < dist p T.circumdisk.center) :
    T ∈ D.triangles := by
  have he : ∀ p ∈ S, p ∉ T.circumdisk.openDisk := by
    intro p hp
    rw [Disk.mem_openDisk, not_lt]
    by_cases h : p ∈ T.vertices
    · exact ((T.circumdisk.mem_circle p).mp (T.on_circle h)).ge
    · exact (hs p hp h).le
  have hL := (trianglePlane_mem_polygonPlanes_iff (T := T) (Finset.coe_subset.mpr hv)).mpr he
  refine mem_triangles_of_contacts_eq_vertices D hL (Set.Subset.antisymm ?_
    (vertices_subset_trianglePlane_contacts (Finset.coe_subset.mpr hv)))
  rw [trianglePlane_contacts]
  rintro p ⟨hp, hc⟩
  by_contra hn
  exact (hs p hp hn).ne' ((T.circumdisk.mem_circle p).mp hc)

theorem LiftPlane.ncard_contacts_of_generalPosition (hg : GeneralPosition S)
    (hL : L ∈ polygonPlanes S) : (L.contacts S).ncard = 3 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hL.2
  obtain ⟨O, _, _, he⟩ := contact_disk hL.1 ha hb hab
  have ht : L.contacts S = {a, b, c} := by
    refine Set.Subset.antisymm ?_ (Set.insert_subset ha (Set.pair_subset hb hc))
    intro d hd
    by_contra hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
    exact hg.2 O d hd.1 a ha.1 b hb.1 c hc.1 hn.1 hn.2.1 hn.2.2 hab hac hbc
      ⟨(he.subset hd).2, (he.subset ha).2, (he.subset hb).2, (he.subset hc).2⟩
  rw [ht, Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

theorem contacts_eq_vertices_of_generalPosition (hg : GeneralPosition S)
    (hv : T.vertices ⊆ S) (he : ∀ p ∈ S, p ∉ T.circumdisk.openDisk) :
    (trianglePlane T).contacts S = (T.vertices : Set Pt) := by
  have hsub := Finset.coe_subset.mpr hv
  have hL := (trianglePlane_mem_polygonPlanes_iff (T := T) hsub).mpr he
  refine (Set.eq_of_subset_of_ncard_le (vertices_subset_trianglePlane_contacts hsub) ?_
    (S.finite_toSet.subset ((trianglePlane T).contacts_subset S))).symm
  rw [ncard_contacts_of_generalPosition hg hL, Set.ncard_coe_finset, T.card_vertices]

theorem mem_triangles_iff_of_generalPosition (hg : GeneralPosition S)
    (D : DelaunayTriangulation S) :
    T ∈ D.triangles ↔ T.vertices ⊆ S ∧ ∀ p ∈ S, p ∉ T.circumdisk.openDisk := by
  refine ⟨fun h => ⟨D.vertices_subset T h, D.empty_disk T h⟩, ?_⟩
  rintro ⟨hv, he⟩
  exact mem_triangles_of_contacts_eq_vertices D
    ((trianglePlane_mem_polygonPlanes_iff (T := T) (Finset.coe_subset.mpr hv)).mpr he)
    (contacts_eq_vertices_of_generalPosition hg hv he)

theorem mem_triangles_iff_strict_empty_disk_of_generalPosition (hg : GeneralPosition S)
    (D : DelaunayTriangulation S) :
    T ∈ D.triangles ↔ T.vertices ⊆ S ∧
      ∀ p ∈ S, p ∉ T.vertices → T.circumdisk.radius < dist p T.circumdisk.center := by
  refine ⟨fun h => ⟨D.vertices_subset T h, ?_⟩,
    fun h => mem_triangles_of_strict_empty_disk D h.1 h.2⟩
  have hc := contacts_eq_vertices_of_generalPosition hg (D.vertices_subset T h) (D.empty_disk T h)
  rw [trianglePlane_contacts] at hc
  intro p hp hn
  exact lt_of_le_of_ne (not_lt.mp ((T.circumdisk.mem_openDisk p).not.mp (D.empty_disk T h p hp)))
    fun he => hn (hc.subset ⟨hp, (T.circumdisk.mem_circle p).mpr he.symm⟩)

theorem trianglePlane_bijOn_of_generalPosition (hg : GeneralPosition S)
    (D : DelaunayTriangulation S) :
    Set.BijOn trianglePlane (D.triangles : Set Triangle) (polygonPlanes S) := by
  have he {U : Triangle} (hU : U ∈ D.triangles) :=
    contacts_eq_vertices_of_generalPosition hg (D.vertices_subset U hU) (D.empty_disk U hU)
  refine ⟨fun U hU => (trianglePlane_mem_polygonPlanes_iff (T := U)
    (Finset.coe_subset.mpr (D.vertices_subset U hU))).mpr (D.empty_disk U hU), ?_, ?_⟩
  · intro U hU V hV hp
    apply triangle_eq_of_vertices_eq
    apply Finset.coe_injective
    rw [← he hU, ← he hV, hp]
  · intro M hM
    obtain ⟨U, hU⟩ := (restrictToPolygon D hM).nonempty
    exact ⟨U, (mem_restrictToPolygon_iff D hM).mp hU⟩

theorem graph_eq_forcedGraph_of_generalPosition (hg : GeneralPosition S)
    (D : DelaunayTriangulation S) : D.graph = forcedGraph (Subtype.val : S → Pt) := by
  refine le_antisymm ?_ (forcedGraph_le D)
  intro u v huv
  by_contra hn
  obtain ⟨T, U, _, _, h, k, hne, _, _, hp, _⟩ :=
    exists_two_incidentTriangles_of_optionalGraph_adj D (optionalGraph_adj_iff.mpr ⟨huv, hn⟩)
  exact hne ((trianglePlane_bijOn_of_generalPosition hg D).injOn h.mem k.mem hp)

theorem delaunayTriangulation_eq_of_generalPosition (hg : GeneralPosition S)
    (D E : DelaunayTriangulation S) : D = E := by
  apply triangulation_eq_of_triangles_eq
  ext T
  rw [mem_triangles_iff_of_generalPosition hg D, mem_triangles_iff_of_generalPosition hg E]

@[instance_reducible]
noncomputable def uniqueDelaunayTriangulation (hg : GeneralPosition S) (h3 : 3 ≤ S.card) :
    Unique (DelaunayTriangulation S) where
  default := Classical.choice (nonempty_delaunayTriangulation (by
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
    exact fun h => hg.1 a ha b hb c hc hab hac hbc
      (h.subset (Set.insert_subset ha (Set.pair_subset hb hc)))))
  uniq D := delaunayTriangulation_eq_of_generalPosition hg D _

end DelaunayDirect.GPMotion
