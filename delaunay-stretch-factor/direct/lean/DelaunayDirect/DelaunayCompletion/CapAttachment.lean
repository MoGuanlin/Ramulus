module

public import DelaunayDirect.DelaunayCompletion.RelabelCap

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

namespace IndexedFaces

variable {ι : Type*} [DecidableEq ι] {F G : Finset (ι × ι × ι)}
  {x y : ι} {s : Finset ι}

theorem vertices_union (F G : Finset (ι × ι × ι)) :
    vertices (F ∪ G) = vertices F ∪ vertices G :=
  Finset.union_biUnion

theorem simplices_union (F G : Finset (ι × ι × ι)) :
    simplices (F ∪ G) = simplices F ∪ simplices G :=
  Finset.union_biUnion

theorem subset_vertices_of_mem_simplices (hs : s ∈ simplices F) : s ⊆ vertices F := by
  obtain ⟨t, ht, h⟩ := mem_simplices.mp hs
  exact h.trans (corners_subset_vertices ht)

theorem Exposed.pair_subset (e : Exposed F x y) : {x, y} ⊆ vertices F :=
  Finset.insert_subset e.ends.1 (Finset.singleton_subset_iff.mpr e.ends.2)

theorem Exposed.subface_mem (e : Exposed F x y) (hs : s ⊆ {x, y}) : s ∈ simplices F := by
  obtain ⟨t, ht, he⟩ := e.unique.exists
  exact mem_simplices.mpr ⟨t, ht, hs.trans (Finset.insert_subset he.ends.1
    (Finset.singleton_subset_iff.mpr he.ends.2))⟩

theorem Exposed.unique_union (e : Exposed F x y) (e' : Exposed G y x) :
    ∃! t, t ∈ F ∪ G ∧ Traverses t x y := by
  obtain ⟨t, ⟨ht, hs⟩, hu⟩ := e.unique
  refine ⟨t, ⟨Finset.mem_union_left _ ht, hs⟩, fun u h => hu u ⟨?_, h.2⟩⟩
  exact (Finset.mem_union.mp h.1).resolve_right fun hg => e'.no_reverse u hg h.2

end IndexedFaces

namespace CapIndex
open IndexedFaces

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)}
  {m : ℕ} {f : ℕ → ι} {s : Finset ι} {t : ι × ι × ι}

theorem vertices_relabel_faces (hm : 0 < m) (f : ℕ → ι) :
    vertices (relabel (faces m) f) = {f 0, f (2 * m)} ∪ (fresh m).image f := by
  have h : Finset.Icc 0 (2 * m) = {0, 2 * m} ∪ fresh m := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      fresh, Finset.mem_Ioo]
    omega
  rw [vertices_relabel, (faces_stage hm).slots, h, Finset.image_union,
    Finset.image_insert, Finset.image_singleton]

theorem face_has_fresh (hm : 0 < m) (ht : t ∈ relabel (faces m) f) :
    ∃ i ∈ fresh m, f i ∈ corners t := by
  obtain ⟨⟨a, b, c⟩, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨_, _, _, _, ha | hb⟩ := face_slots hm hu
  · exact ⟨a, ha, Finset.mem_insert_self _ _⟩
  · exact ⟨b, hb, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

variable (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m)))
  (hn : ∀ i ∈ fresh m, f i ∉ vertices F) (e : Exposed F (f 0) (f (2 * m)))

include hn in
theorem disjoint_fresh : Disjoint (vertices F) ((fresh m).image f) := by
  rw [Finset.disjoint_left]
  intro x hx h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  exact hn i hi hx

include hm hn in
theorem disjoint_faces : Disjoint F (relabel (faces m) f) := by
  rw [Finset.disjoint_left]
  intro t ht hg
  obtain ⟨i, hi, h⟩ := face_has_fresh hm hg
  exact hn i hi (corners_subset_vertices ht h)

include hm hn in
theorem retain_faces : F ⊂ F ∪ relabel (faces m) f := by
  have ha : relabelFace f (apex m) ∈ relabel (faces m) f :=
    Finset.mem_image_of_mem _ (mem_faces.mpr (Or.inl rfl))
  have hd := Finset.disjoint_left.mp (disjoint_faces hm hn)
  exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
    ⟨_, Finset.mem_union_right _ ha, fun h => hd h ha⟩

include hm hf hn in
theorem card_union_faces :
    (F ∪ relabel (faces m) f).card = F.card + (2 * m - 1) := by
  rw [Finset.card_union_of_disjoint (disjoint_faces hm hn),
    card_relabel (injOn_faces hm hf), card_faces hm]

include hm e in
theorem vertices_union_faces :
    vertices (F ∪ relabel (faces m) f) = vertices F ∪ (fresh m).image f := by
  rw [vertices_union, vertices_relabel_faces hm, ← Finset.union_assoc,
    Finset.union_eq_left.mpr e.pair_subset]

include hm hf hn e in
theorem card_vertices_union_faces :
    (vertices (F ∪ relabel (faces m) f)).card = (vertices F).card + (2 * m - 1) := by
  have hi : Set.InjOn f (fresh m) := by
    rw [fresh, Finset.coe_Ioo]
    exact hf.mono Set.Ioo_subset_Icc_self
  rw [vertices_union_faces hm e, Finset.card_union_of_disjoint (disjoint_fresh hn),
    Finset.card_image_of_injOn hi, card_fresh]

include hm hn e in
theorem vertices_inter_faces :
    vertices F ∩ vertices (relabel (faces m) f) = {f 0, f (2 * m)} := by
  rw [vertices_relabel_faces hm, Finset.inter_union_distrib_left,
    Finset.inter_eq_right.mpr e.pair_subset, Finset.disjoint_iff_inter_eq_empty.mp
      (disjoint_fresh hn), Finset.union_empty]

include hm hn e in
theorem old_subface (hs : s ⊆ vertices F) (ht : s ∈ simplices (relabel (faces m) f)) :
    s ⊆ {f 0, f (2 * m)} := by
  rw [← vertices_inter_faces hm hn e]
  exact Finset.subset_inter hs (subset_vertices_of_mem_simplices ht)

include hm hn e in
theorem old_simplex_iff (hs : s ⊆ vertices F) :
    s ∈ simplices (F ∪ relabel (faces m) f) ↔ s ∈ simplices F := by
  rw [simplices_union, Finset.mem_union]
  exact or_iff_left_of_imp fun ht => e.subface_mem (old_subface hm hn e hs ht)

include hm hf hn e in
theorem simplices_inter_faces :
    simplices F ∩ simplices (relabel (faces m) f) = ({f 0, f (2 * m)} : Finset ι).powerset := by
  ext s
  rw [Finset.mem_inter, Finset.mem_powerset]
  refine ⟨fun h => old_subface hm hn e (subset_vertices_of_mem_simplices h.1) h.2,
    fun hs => ⟨e.subface_mem hs, (relabel_faces_exposed hm hf).subface_mem ?_⟩⟩
  rwa [Finset.pair_comm]

include hm hf hn e in
theorem realization_inter_faces :
    realization F ∩ realization (relabel (faces m) f) =
      segment ℝ (basisVertex (f 0)) (basisVertex (f (2 * m))) :=
  (realization_inter_of_powerset (simplices_inter_faces hm hf hn e)).trans (simplex_pair _ _)

include hm hf e in
theorem paired_base :
    (∃! t, t ∈ F ∪ relabel (faces m) f ∧ Traverses t (f 0) (f (2 * m))) ∧
    (∃! t, t ∈ F ∪ relabel (faces m) f ∧ Traverses t (f (2 * m)) (f 0)) := by
  have k := relabel_faces_exposed hm hf
  exact ⟨e.unique_union k, by rw [Finset.union_comm]; exact k.unique_union e⟩

end CapIndex

namespace IndexedFaces.DiskAtEdge
open CapIndex

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {B : Set (ι → ℝ)}
  {m : ℕ} {f : ℕ → ι}

section
variable (d : DiskAtEdge F (f 0) (f (2 * m)) B) (hm : 0 < m)
  (hf : Set.InjOn f (Set.Icc 0 (2 * m))) (hn : ∀ i ∈ fresh m, f i ∉ vertices F)

include d hm hf hn

theorem cap_arcs :
    ∃ rim : unitInterval ≃ₜ labeledPath f 0 (2 * m),
      BoundaryArcs d.rim rim ∧ (rim unitInterval.half).val = basisVertex (f m) := by
  obtain ⟨rim, h, hz⟩ := relabel_faces_leg_arcs hm hf
  exact ⟨rim, d.arcs.gluedArcs d.disk h (relabel_faces_disk_forward hm hf)
    (realization_inter_faces hm hf hn d.exposed), hz⟩

theorem rim_inter_cap :
    B ∩ labeledPath f 0 (2 * m) = {basisVertex (f 0), basisVertex (f (2 * m))} := by
  obtain ⟨_, h, _⟩ := d.cap_arcs hm hf hn
  rw [h.inter, rim_zero, rim_one]

theorem attach_cap :
    IsDiskWithBoundary (realization (F ∪ IndexedFaces.relabel (faces m) f))
      (B ∪ labeledPath f 0 (2 * m)) := by
  obtain ⟨_, h, _⟩ := relabel_faces_leg_arcs hm hf
  rw [realization_union]
  exact d.arcs.glue d.disk h (relabel_faces_disk_forward hm hf)
    (realization_inter_faces hm hf hn d.exposed)

theorem cap_old_mem_boundary_iff {w : ι → ℝ} (hw : w ∈ realization F) :
    w ∈ B ∪ labeledPath f 0 (2 * m) ↔ w ∈ B := by
  obtain ⟨_, h, _⟩ := relabel_faces_leg_arcs hm hf
  exact d.arcs.mem_glued_boundary_iff h (relabel_faces_disk_forward hm hf)
    (realization_inter_faces hm hf hn d.exposed) hw

theorem cap_mem_boundary_iff {w : ι → ℝ}
    (hw : w ∈ realization (IndexedFaces.relabel (faces m) f)) :
    w ∈ B ∪ labeledPath f 0 (2 * m) ↔ w ∈ labeledPath f 0 (2 * m) := by
  obtain ⟨_, h, _⟩ := relabel_faces_leg_arcs hm hf
  rw [Set.union_comm]
  exact h.mem_glued_boundary_iff d.arcs d.disk
    ((Set.inter_comm _ _).trans (realization_inter_faces hm hf hn d.exposed)) hw

theorem cap_base_mem_boundary_iff (t : unitInterval) :
    (edgeParam d.exposed.ne t).val ∈ B ∪ labeledPath f 0 (2 * m) ↔ t = 0 ∨ t = 1 := by
  have hw := d.exposed.edge_subset (edgeParam d.exposed.ne t).property
  rw [d.cap_old_mem_boundary_iff hm hf hn hw, d.arcs.cut_mem_rim_iff]

end

theorem attach_single_cap (d : DiskAtEdge F (f 0) (f 2) B)
    (hf : Set.InjOn f (Set.Icc 0 2)) (hn : f 1 ∉ vertices F) :
    IsDiskWithBoundary (realization (insert (f 1, f 2, f 0) F))
        (B ∪ twoSides (f 0) (f 1) (f 2)) ∧
      (insert (f 1, f 2, f 0) F).card = F.card + 1 ∧
      vertices (insert (f 1, f 2, f 0) F) = insert (f 1) (vertices F) ∧
      (vertices (insert (f 1, f 2, f 0) F)).card = (vertices F).card + 1 := by
  have hn' : ∀ i ∈ fresh 1, f i ∉ vertices F := by simp [single.2, hn]
  have he : F ∪ IndexedFaces.relabel (faces 1) f = insert (f 1, f 2, f 0) F := by
    rw [single.1, IndexedFaces.relabel, Finset.image_singleton, Finset.union_singleton]
    rfl
  rw [← he, ← labeledPath_one]
  refine ⟨d.attach_cap Nat.one_pos hf hn', card_union_faces Nat.one_pos hf hn', ?_,
    card_vertices_union_faces Nat.one_pos hf hn' d.exposed⟩
  rw [vertices_union_faces Nat.one_pos d.exposed, single.2, Finset.image_singleton,
    Finset.union_singleton]

end IndexedFaces.DiskAtEdge
end DelaunayDirect.DelaunayCompletion
