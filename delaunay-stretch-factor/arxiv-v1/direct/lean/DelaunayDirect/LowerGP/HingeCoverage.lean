module

public import DelaunayDirect.LowerGP.HullCoverage
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Topology.NhdsWithin

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology

namespace Face.Clockwise

variable {G F : Face Site} {x : Point} (hG : G.Clockwise)
include hG

theorem other_sides_neg (hx : x ∈ openSegment ℝ G.src.point G.dst.point) :
    orient G.dst.point G.apex.point x < 0 ∧ orient G.apex.point G.src.point x < 0 := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hx
  rw [orient_lineMap, orient_lineMap,
    orient_eq_zero_of_mem_segment (left_mem_segment ℝ G.dst.point G.apex.point),
    orient_eq_zero_of_mem_segment (right_mem_segment ℝ G.apex.point G.src.point),
    mul_zero, add_zero, mul_zero, zero_add]
  exact ⟨mul_neg_of_pos_of_neg (sub_pos.mpr ht') hG.rot, mul_neg_of_pos_of_neg ht hG.rot.rot⟩

theorem eventually_mem_hull_iff (hx : x ∈ openSegment ℝ G.src.point G.dst.point) :
    ∀ᶠ y in 𝓝 x, y ∈ G.hull ↔ orient G.src.point G.dst.point y ≤ 0 := by
  obtain ⟨h₁, h₂⟩ := hG.other_sides_neg hx
  have near {a b : Point} (h : orient a b x < 0) : ∀ᶠ y in 𝓝 x, orient a b y < 0 :=
    (isOpen_lt (continuous_orient a b) continuous_const).mem_nhds h
  filter_upwards [near h₁, near h₂] with y hy₁ hy₂
  exact (mem_triangle_iff hG).trans (and_iff_left ⟨hy₁.le, hy₂.le⟩)

variable (hF : F.Clockwise) (he : F.edge = G.edge.swap)
include hF he

theorem hull_inter_of_reverse :
    G.hull ∩ F.hull = segment ℝ G.src.point G.dst.point := by
  have hs : F.src = G.dst := congrArg Prod.fst he
  have hd : F.dst = G.src := congrArg Prod.snd he
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨hle, heq⟩ := triangle_support hG hx
    have hge := (triangle_support hF hy).1
    rw [hs, hd, orient_swap_left, neg_nonpos] at hge
    exact heq.mp (hle.antisymm hge)
  · intro hx
    refine ⟨G.segment_subset_hull hx, F.segment_subset_hull ?_⟩
    rwa [hs, hd, segment_symm]

theorem openSegment_subset_interior_union :
    openSegment ℝ G.src.point G.dst.point ⊆ interior (G.hull ∪ F.hull) := by
  intro x hx
  have hs : F.src = G.dst := congrArg Prod.fst he
  have hd : F.dst = G.src := congrArg Prod.snd he
  have hx' : x ∈ openSegment ℝ F.src.point F.dst.point := by
    rwa [hs, hd, openSegment_symm]
  rw [mem_interior_iff_mem_nhds, ← eventually_mem_set]
  filter_upwards [hG.eventually_mem_hull_iff hx, hF.eventually_mem_hull_iff hx'] with y hy hy'
  rw [mem_union, hy, hy', hs, hd, orient_swap_left, neg_nonpos]
  exact le_total _ _

end Face.Clockwise

namespace Face

variable {ι : Type*} {s : ι → Site} {G F : Face ι} {x : Point}

theorem sides_rot (F : Face ι) : F.rot.sides = F.sides :=
  (add_rotate ({F} : Multiset _) {F.rot} {F.rot.rot}).symm

theorem sides_eq_of_mem_sides (hg : G ∈ F.sides) : G.sides = F.sides := by
  simp only [sides, Multiset.mem_add, Multiset.mem_singleton] at hg
  rcases hg with (rfl | rfl) | rfl <;> simp only [sides_rot]

theorem eq_of_mem_sides_of_mem_openSegment (hf : (F.map s).Clockwise) (hg : G ∈ F.sides)
    (hx : x ∈ openSegment ℝ (s F.src).point (s F.dst).point)
    (hy : x ∈ segment ℝ (s G.src).point (s G.dst).point) : G = F := by
  obtain ⟨h₁, h₂⟩ := hf.other_sides_neg hx
  have hz := orient_eq_zero_of_mem_segment hy
  simp only [sides, Multiset.mem_add, Multiset.mem_singleton] at hg
  rcases hg with (rfl | rfl) | rfl
  · rfl
  · exact (h₁.ne hz).elim
  · exact (h₂.ne hz).elim

end Face

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S} {J : Hinge D.Vertex}
    {x : Point}

namespace Built

variable (B : Built h k D)
include B

theorem hinge_mem_faceSides (hJ : J ∈ D.hinges) :
    J.before ∈ D.faceSides ∧ J.after ∈ D.faceSides := by
  have mem {G : Face D.Vertex} (hg : G ∈ J.sides) : G ∈ D.faceSides := by
    rw [faceSides, B.partition, Multiset.mem_add]
    exact .inr (Multiset.mem_bind.mpr ⟨J, Multiset.mem_coe.mpr hJ, hg⟩)
  exact ⟨mem (by simp [Hinge.sides]), mem (by simp [Hinge.sides])⟩

theorem hinge_hulls (hJ : J ∈ D.hinges) :
    (J.before.map D.site).hull ∩ (J.after.map D.site).hull =
      segment ℝ (D.site J.before.src).point (D.site J.before.dst).point ∧
    openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point ⊆
      interior ((J.before.map D.site).hull ∪ (J.after.map D.site).hull) := by
  obtain ⟨hb, ha⟩ := B.hinge_mem_faceSides hJ
  have cb := B.clockwise_of_mem_faceSides hb
  have ca := B.clockwise_of_mem_faceSides ha
  have he : (J.after.map D.site).edge = (J.before.map D.site).edge.swap :=
    congrArg (Prod.map D.site D.site) (B.ok.2.1 J hJ).1
  exact ⟨cb.hull_inter_of_reverse ca he, cb.openSegment_subset_interior_union ca he⟩

theorem hinge_face_indices (hJ : J ∈ D.hinges) :
    ∃ i j : Fin D.faces.length, i ≠ j ∧
      J.before ∈ (D.faces.get i).sides ∧ J.after ∈ (D.faces.get j).sides := by
  obtain ⟨hb, ha⟩ := B.hinge_mem_faceSides hJ
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hb
  obtain ⟨j, hj⟩ := exists_face_index_of_mem_faceSides ha
  refine ⟨i, j, ?_, hi, hj⟩
  rintro rfl
  have he := (Face.hull_map_eq_of_mem_sides hj D.site).trans
    (Face.hull_map_eq_of_mem_sides hi D.site).symm
  have hs := (B.hinge_hulls hJ).1
  rw [he, inter_self] at hs
  have cb := B.clockwise_of_mem_faceSides hb
  obtain ⟨x, hx⟩ := cb.interior_hull_nonempty
  exact (cb.segment_subset_frontier_hull (hs.subset (interior_subset hx))).2 hx

end Built

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem hinge_openSegment_subset_interior_boundaryHull (hJ : J ∈ D.hinges) :
    openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point ⊆
      interior (boundaryHull D.site D.boundary) := by
  obtain ⟨hb, ha⟩ := H.built.hinge_mem_faceSides hJ
  exact (H.built.hinge_hulls hJ).2.trans (interior_mono (union_subset
    (H.faceSide_hull_subset_boundaryHull hb) (H.faceSide_hull_subset_boundaryHull ha)))

theorem face_index_mem_of_mem_interior_biUnion {I : Set (Fin D.faces.length)}
    {i : Fin D.faces.length} (hi : x ∈ ((D.faces.get i).map D.site).hull)
    (hx : x ∈ interior (⋃ j ∈ I, ((D.faces.get j).map D.site).hull)) : i ∈ I := by
  by_contra hn
  have hd : Disjoint (interior ((D.faces.get i).map D.site).hull)
      (⋃ j ∈ I, ((D.faces.get j).map D.site).hull) :=
    Set.disjoint_iUnion₂_right.mpr fun j hj => H.disjoint_face_interior_hull (by
      rintro rfl
      exact hn hj)
  have hc := (hd.mono_right interior_subset).closure_left isOpen_interior
  rw [(H.built.ok.1 _ (D.faces.get_mem i)).1.closure_interior_hull] at hc
  exact Set.disjoint_left.mp hc hi hx

theorem mem_face_hull_iff_of_mem_hinge (hJ : J ∈ D.hinges)
    (hx : x ∈ openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point)
    (l : Fin D.faces.length) :
    x ∈ ((D.faces.get l).map D.site).hull ↔
      J.before ∈ (D.faces.get l).sides ∨ J.after ∈ (D.faces.get l).sides := by
  obtain ⟨hs, hu⟩ := H.built.hinge_hulls hJ
  constructor
  · intro hl
    obtain ⟨i, j, _, hi, hj⟩ := H.built.hinge_face_indices hJ
    have hm : l ∈ ({i, j} : Set (Fin D.faces.length)) := by
      refine H.face_index_mem_of_mem_interior_biUnion hl ?_
      rw [biUnion_pair, ← Face.hull_map_eq_of_mem_sides hi D.site,
        ← Face.hull_map_eq_of_mem_sides hj D.site]
      exact hu hx
    rw [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact .inl hi
    · exact .inr hj
  · have hm := hs.symm.subset (openSegment_subset_segment ℝ _ _ hx)
    rintro (hb | ha)
    · exact Face.hull_map_eq_of_mem_sides hb D.site ▸ hm.1
    · exact Face.hull_map_eq_of_mem_sides ha D.site ▸ hm.2

theorem hinge_incident_faces (hJ : J ∈ D.hinges) :
    ∃ i j : Fin D.faces.length, i ≠ j ∧
      J.before ∈ (D.faces.get i).sides ∧ J.after ∈ (D.faces.get j).sides ∧
      ∀ x ∈ openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point,
        ∀ l : Fin D.faces.length,
          x ∈ ((D.faces.get l).map D.site).hull ↔ l = i ∨ l = j := by
  obtain ⟨hb, ha⟩ := H.built.hinge_mem_faceSides hJ
  obtain ⟨i, j, hn, hi, hj⟩ := H.built.hinge_face_indices hJ
  refine ⟨i, j, hn, hi, hj, fun x hx l => ?_⟩
  rw [H.mem_face_hull_iff_of_mem_hinge hJ hx l]
  exact or_congr
    ⟨fun hl => (H.existsUnique_face_index_of_mem_faceSides hb).unique hl hi, fun e => e ▸ hi⟩
    ⟨fun hl => (H.existsUnique_face_index_of_mem_faceSides ha).unique hl hj, fun e => e ▸ hj⟩

theorem mem_segment_iff_of_mem_hinge (hJ : J ∈ D.hinges)
    (hx : x ∈ openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point)
    {G : Face D.Vertex} (hg : G ∈ D.faceSides) :
    x ∈ segment ℝ (D.site G.src).point (D.site G.dst).point ↔
      G = J.before ∨ G = J.after := by
  have he := (H.built.ok.2.1 J hJ).1
  have hs : J.after.src = J.before.dst := congrArg Prod.fst he
  have hd : J.after.dst = J.before.src := congrArg Prod.snd he
  have hx' : x ∈ openSegment ℝ (D.site J.after.src).point (D.site J.after.dst).point := by
    rwa [hs, hd, openSegment_symm]
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
    have hm : x ∈ ((D.faces.get i).map D.site).hull := by
      rw [← Face.hull_map_eq_of_mem_sides hi D.site]
      exact (G.map D.site).segment_subset_hull hy
    have eq {A : Face D.Vertex} (ha : A ∈ (D.faces.get i).sides)
        (ho : x ∈ openSegment ℝ (D.site A.src).point (D.site A.dst).point) : G = A := by
      have ca := H.built.clockwise_of_mem_faceSides
        (mem_faceSides_of_mem_sides (D.faces.get_mem i) ha)
      rw [← Face.sides_eq_of_mem_sides ha] at hi
      exact Face.eq_of_mem_sides_of_mem_openSegment ca hi ho hy
    exact ((H.mem_face_hull_iff_of_mem_hinge hJ hx i).mp hm).imp
      (fun hb => eq hb hx) (fun ha => eq ha hx')
  · rintro (rfl | rfl)
    · exact openSegment_subset_segment ℝ _ _ hx
    · exact openSegment_subset_segment ℝ _ _ hx'

theorem site_notMem_hinge_openSegment (hJ : J ∈ D.hinges) (u : D.Vertex) :
    (D.site u).point ∉
      openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point := by
  obtain ⟨G, hg, rfl⟩ := H.built.exists_faceSide_src u
  intro hx
  have cb := H.built.clockwise_of_mem_faceSides (H.built.hinge_mem_faceSides hJ).1
  rcases (H.mem_segment_iff_of_mem_hinge hJ hx hg).mp (left_mem_segment ..) with hb | ha
  · rw [hb] at hx
    exact (cb.other_sides_neg hx).2.ne (orient_eq_zero_of_mem_segment (right_mem_segment ..))
  · have hs : J.after.src = J.before.dst := congrArg Prod.fst (H.built.ok.2.1 J hJ).1
    rw [ha, hs] at hx
    exact (cb.other_sides_neg hx).1.ne (orient_eq_zero_of_mem_segment (left_mem_segment ..))

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
