module

public import DelaunayDirect.LowerGP.CircleOrder
import Mathlib.Analysis.Convex.Strict.Extreme

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set Real

variable {n : ℕ} {S : CoreStrip n} (D : RhombusSort S)

def circleHull (i : Fin D.faces.length) (x : D.Vertex → Point) : Set Point :=
  convexHull ℝ (x '' D.circleVertices i)

def CircleSupport (i : Fin D.faces.length) (x : D.Vertex → Point) (G : Face D.Vertex) : Prop :=
  ∀ u ∈ D.circleVertices i, u ≠ G.src → u ≠ G.dst → orient (x G.src) (x G.dst) (x u) < 0

def PairedSides (G A : Face D.Vertex) : Prop :=
  ⟨G, A⟩ ∈ D.hinges ∨ ⟨A, G⟩ ∈ D.hinges

variable {D} {i j k : Fin D.faces.length} {G A : Face D.Vertex} {x : D.Vertex → Point}
    {y : Point}

theorem PairedSides.legal (hp : D.PairedSides G A) {h : ℝ} {m : ℕ} (B : Built h m D) :
    (Hinge.mk G A).Legal D.site := by
  rcases hp with hga | hag
  · exact B.ok.2.1 _ hga
  obtain ⟨he, ha⟩ := B.ok.2.1 _ hag
  exact ⟨congrArg Prod.swap he.symm, (add_comm ..).trans_le ha⟩

theorem PairedSides.strict (hp : D.PairedSides G A) {s : D.Vertex → Site}
    (Q : D.StrictPlacement s) : (Hinge.mk G A).Strict s := by
  rcases hp with hga | hag
  · exact Q.strict _ hga
  obtain ⟨he, ha⟩ := Q.strict _ hag
  exact ⟨congrArg Prod.swap he.symm, (add_comm ..).trans_lt ha⟩

theorem moved_face_hull_eq_convexHull (D : RhombusSort S) (x : D.Vertex → Point)
    (j : Fin D.faces.length) :
    ((D.faces.get j).map (D.withPoints x)).hull = convexHull ℝ (x '' D.faceVertices j) := by
  rw [D.faceVertices_eq, image_insert_eq, image_insert_eq, image_singleton]
  rfl

theorem CircleOrder.notMem_interior_circleHull (P : D.CircleOrder i x) {u : D.Vertex}
    (hu : u ∈ D.circleVertices i) : x u ∉ interior (D.circleHull i x) := by
  have hd := disjoint_interior_extremePoints (D.circleHull i x)
  rw [circleHull, P.extremePoints] at hd
  exact fun hi => Set.disjoint_left.mp hd hi (mem_image_of_mem x hu)

theorem CircleSupport.hull_support (hs : D.CircleSupport i x G) (hy : y ∈ D.circleHull i x) :
    orient (x G.src) (x G.dst) y ≤ 0 ∧
      (orient (x G.src) (x G.dst) y = 0 ↔ y ∈ segment ℝ (x G.src) (x G.dst)) := by
  have hsub : D.circleHull i x ⊆ {z | orient (x G.src) (x G.dst) z ≤ 0 ∧
      (orient (x G.src) (x G.dst) z = 0 → z ∈ segment ℝ (x G.src) (x G.dst))} := by
    refine convexHull_min ?_ (convex_right_with_segment ..)
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_ne u G.src with rfl | ha
    · exact ⟨(orient_eq_zero_of_mem_segment (left_mem_segment ..)).le,
        fun _ => left_mem_segment ..⟩
    rcases eq_or_ne u G.dst with rfl | hb
    · exact ⟨(orient_eq_zero_of_mem_segment (right_mem_segment ..)).le,
        fun _ => right_mem_segment ..⟩
    have hlt := hs u hu ha hb
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
  exact ⟨(hsub hy).1, (hsub hy).2, orient_eq_zero_of_mem_segment⟩

namespace Sorted

variable {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem moved_face_hull_subset_circleHull (x : D.Vertex → Point) (hj : j ∈ D.equalityFaces i) :
    ((D.faces.get j).map (D.withPoints x)).hull ⊆ D.circleHull i x := by
  rw [moved_face_hull_eq_convexHull]
  exact convexHull_mono (image_mono (H.mem_equalityFaces_iff_faceVertices_subset.mp hj))

theorem circle_side_endpoints (hj : j ∈ D.equalityFaces i) (hg : G ∈ (D.faces.get j).sides) :
    G.src ∈ D.circleVertices i ∧ G.dst ∈ D.circleVertices i := by
  have hs := H.mem_equalityFaces_iff_faceVertices_subset.mp hj
  exact ⟨hs ((mem_incidentFaces_iff_of_mem_sides hg).mpr (.inl rfl)),
    hs ((mem_incidentFaces_iff_of_mem_sides hg).mpr (.inr (.inl rfl)))⟩

theorem boundary_or_pairedSides (hg : G ∈ (D.faces.get j).sides) :
    G ∈ D.boundary ∨ ∃ k, j ≠ k ∧ ∃ A ∈ (D.faces.get k).sides, D.PairedSides G A := by
  have hs := mem_faceSides_of_mem_sides (D.faces.get_mem j) hg
  rcases H.built.mem_faceSides_iff.mp hs with hb | ⟨J, hJ, hside⟩
  · exact .inl hb
  obtain ⟨a, b, hn, ha, hb⟩ := H.built.hinge_face_indices hJ
  have hu := H.existsUnique_face_index_of_mem_faceSides hs
  rcases hside with rfl | rfl
  · exact .inr ⟨b, (hu.unique hg ha).symm ▸ hn, _, hb, .inl hJ⟩
  · exact .inr ⟨a, (hu.unique hg hb).symm ▸ hn.symm, _, ha, .inr hJ⟩

theorem mem_equalityFaces_iff_of_pairedSides (hj : j ∈ D.equalityFaces i)
    (hg : G ∈ (D.faces.get j).sides) (ha : A ∈ (D.faces.get k).sides) (hp : D.PairedSides G A) :
    k ∈ D.equalityFaces i ↔ (G.map D.site).angle + (A.map D.site).angle = π := by
  rcases hp with hga | hag
  · exact H.mem_equalityFaces_iff_of_hinge (k := k) (J := ⟨G, A⟩) hj hga (.inl ⟨hg, ha⟩)
  rw [add_comm]
  exact H.mem_equalityFaces_iff_of_hinge (k := k) (J := ⟨A, G⟩) hj hag (.inr ⟨ha, hg⟩)

theorem equalityRegion_right_of_strict (hj : j ∈ D.equalityFaces i)
    (hg : G ∈ (D.faces.get j).sides) (ha : A ∈ (D.faces.get k).sides)
    (hs : (Hinge.mk G A).Strict D.site) (hy : y ∈ D.equalityRegion i) :
    orient (D.site G.src).point (D.site G.dst).point y ≤ 0 := by
  have cg := H.built.clockwise_of_mem_faceSides (mem_faceSides_of_mem_sides (D.faces.get_mem j) hg)
  have ca := H.built.clockwise_of_mem_faceSides (mem_faceSides_of_mem_sides (D.faces.get_mem k) ha)
  have hr : (A.map D.site).edge = (G.map D.site).edge.swap := congrArg (Prod.map D.site D.site) hs.1
  have hle := (H.mem_equalityRegion_iff hy.1).mp hy k
  change ((D.faces.get i).map D.site).heightPlane = ((D.faces.get j).map D.site).heightPlane at hj
  rw [hj, ← H.built.heightPlane_eq_of_mem_sides hg, ← H.built.heightPlane_eq_of_mem_sides ha,
    ← sub_nonpos, Face.heightPlane_sub_of_reverse hr] at hle
  exact le_of_not_gt fun hpos => hle.not_gt (mul_pos hpos ((cg.cot_add_cot_pos_iff ca).mpr hs.2))

theorem circleSupport_of_equalityRegion_right (P : D.CircleOrder i x)
    (hj : j ∈ D.equalityFaces i) (hg : G ∈ (D.faces.get j).sides)
    (hr : ∀ y ∈ D.equalityRegion i, orient (D.site G.src).point (D.site G.dst).point y ≤ 0) :
    D.CircleSupport i x G := by
  obtain ⟨ha, hb⟩ := H.circle_side_endpoints hj hg
  have hn : G.src ≠ G.dst := fun he =>
    (H.clockwise_of_circleOrder P hj hg).src_point_ne_dst_point (congrArg x he)
  intro u hu hua hub
  refine lt_of_le_of_ne (le_of_not_gt fun hp => ?_)
    (P.orient_ne_zero ha hb hu hn hua.symm hub.symm)
  exact (hr _ (H.mem_circleVertices_iff.mp hu)).not_gt ((P.orient_pos_iff ha hb hu).mp hp)

theorem segment_subset_frontier_circleHull (P : D.CircleOrder i x) (hj : j ∈ D.equalityFaces i)
    (hg : G ∈ (D.faces.get j).sides) (hs : D.CircleSupport i x G) :
    segment ℝ (x G.src) (x G.dst) ⊆ frontier (D.circleHull i x) := by
  obtain ⟨ha, hb⟩ := H.circle_side_endpoints hj hg
  have hm : segment ℝ (x G.src) (x G.dst) ⊆ D.circleHull i x :=
    segment_subset_convexHull (mem_image_of_mem x ha) (mem_image_of_mem x hb)
  intro y hy
  refine (mem_frontier_iff_notMem_interior (hm hy)).mpr fun hi => ?_
  have ht := orient_neg_of_mem_interior (fun _ hz => (hs.hull_support hz).1)
    (H.clockwise_of_circleOrder P hj hg) hi
  exact ht.ne (orient_eq_zero_of_mem_segment hy)

theorem circle_hulls_of_reverse (P : D.CircleOrder i x)
    (hj : j ∈ D.equalityFaces i) (hg : G ∈ (D.faces.get j).sides)
    (hk : k ∈ D.equalityFaces i) (ha : A ∈ (D.faces.get k).sides) (hr : A.edge = G.edge.swap) :
    ((D.faces.get j).map (D.withPoints x)).hull ∩ ((D.faces.get k).map (D.withPoints x)).hull =
        segment ℝ (x G.src) (x G.dst) ∧
      openSegment ℝ (x G.src) (x G.dst) ⊆
        interior (((D.faces.get j).map (D.withPoints x)).hull ∪
          ((D.faces.get k).map (D.withPoints x)).hull) := by
  have cg := H.clockwise_of_circleOrder P hj hg
  have ca := H.clockwise_of_circleOrder P hk ha
  have he : (A.map (D.withPoints x)).edge = (G.map (D.withPoints x)).edge.swap :=
    congrArg (Prod.map (D.withPoints x) (D.withPoints x)) hr
  rw [← Face.hull_map_eq_of_mem_sides hg, ← Face.hull_map_eq_of_mem_sides ha]
  exact ⟨cg.hull_inter_of_reverse ca he, cg.openSegment_subset_interior_union ca he⟩

theorem openSegment_subset_interior_circleHull_of_reverse (P : D.CircleOrder i x)
    (hj : j ∈ D.equalityFaces i) (hg : G ∈ (D.faces.get j).sides)
    (hk : k ∈ D.equalityFaces i) (ha : A ∈ (D.faces.get k).sides) (hr : A.edge = G.edge.swap) :
    openSegment ℝ (x G.src) (x G.dst) ⊆ interior (D.circleHull i x) :=
  (H.circle_hulls_of_reverse P hj hg hk ha hr).2.trans (interior_mono (union_subset
    (H.moved_face_hull_subset_circleHull x hj) (H.moved_face_hull_subset_circleHull x hk)))

theorem circleSupport_iff_strict_of_pairedSides (P : D.CircleOrder i x)
    (hj : j ∈ D.equalityFaces i) (hg : G ∈ (D.faces.get j).sides)
    (ha : A ∈ (D.faces.get k).sides) (hp : D.PairedSides G A) :
    D.CircleSupport i x G ↔ (Hinge.mk G A).Strict D.site := by
  obtain ⟨hr, hl⟩ := hp.legal H.built
  constructor
  · intro hs
    refine ⟨hr, hl.lt_of_ne fun hw => ?_⟩
    have hk := (H.mem_equalityFaces_iff_of_pairedSides hj hg ha hp).mpr hw
    have hm := midpoint_mem_openSegment (𝕜 := ℝ) (x G.src) (x G.dst)
    have hf := H.segment_subset_frontier_circleHull P hj hg hs (openSegment_subset_segment ℝ _ _ hm)
    exact hf.2 (H.openSegment_subset_interior_circleHull_of_reverse P hj hg hk ha hr hm)
  · intro hs
    exact H.circleSupport_of_equalityRegion_right P hj hg fun _ hy =>
      H.equalityRegion_right_of_strict hj hg ha hs hy

theorem circle_side_cases (P : D.CircleOrder i x) (hj : j ∈ D.equalityFaces i)
    (hg : G ∈ (D.faces.get j).sides) :
    D.CircleSupport i x G ∨
      ∃ k ∈ D.equalityFaces i, j ≠ k ∧ ∃ A ∈ (D.faces.get k).sides,
        D.PairedSides G A ∧ A.edge = G.edge.swap ∧
          (G.map D.site).angle + (A.map D.site).angle = π := by
  rcases H.boundary_or_pairedSides hg with hb | ⟨k, hn, A, ha, hp⟩
  · exact .inl (H.circleSupport_of_equalityRegion_right P hj hg fun _ hy =>
      (H.boundary_support hb hy.1).1)
  obtain ⟨hr, hl⟩ := hp.legal H.built
  rcases hl.lt_or_eq with hs | hw
  · exact .inl ((H.circleSupport_iff_strict_of_pairedSides P hj hg ha hp).mpr ⟨hr, hs⟩)
  exact .inr ⟨k, (H.mem_equalityFaces_iff_of_pairedSides hj hg ha hp).mpr hw,
    hn, A, ha, hp, hr, hw⟩

theorem mem_interior_circleHull_iff_of_openSegment (P : D.CircleOrder i x)
    (hj : j ∈ D.equalityFaces i) (hg : G ∈ (D.faces.get j).sides)
    (hy : y ∈ openSegment ℝ (x G.src) (x G.dst)) :
    y ∈ interior (D.circleHull i x) ↔ ¬ D.CircleSupport i x G := by
  refine ⟨fun hi hs => (H.segment_subset_frontier_circleHull P hj hg hs
    (openSegment_subset_segment ℝ _ _ hy)).2 hi, fun hn => ?_⟩
  obtain ⟨k, hk, _, A, ha, _, hr, _⟩ := (H.circle_side_cases P hj hg).resolve_left hn
  exact H.openSegment_subset_interior_circleHull_of_reverse P hj hg hk ha hr hy

theorem circle_neighbor_of_mem_interior (P : D.CircleOrder i x)
    (hj : j ∈ D.equalityFaces i) (hg : G ∈ (D.faces.get j).sides)
    (hy : y ∈ segment ℝ (x G.src) (x G.dst)) (hi : y ∈ interior (D.circleHull i x)) :
    y ∈ openSegment ℝ (x G.src) (x G.dst) ∧
      ∃ k ∈ D.equalityFaces i, j ≠ k ∧ ∃ A ∈ (D.faces.get k).sides,
        D.PairedSides G A ∧ A.edge = G.edge.swap ∧
        y ∈ interior (((D.faces.get j).map (D.withPoints x)).hull ∪
          ((D.faces.get k).map (D.withPoints x)).hull) := by
  obtain ⟨ha, hb⟩ := H.circle_side_endpoints hj hg
  rw [← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff] at hy
  rcases hy with rfl | rfl | ho
  · exact (P.notMem_interior_circleHull ha hi).elim
  · exact (P.notMem_interior_circleHull hb hi).elim
  have hn := (H.mem_interior_circleHull_iff_of_openSegment P hj hg ho).mp hi
  obtain ⟨k, hk, hne, A, hA, hp, hr, _⟩ := (H.circle_side_cases P hj hg).resolve_left hn
  exact ⟨ho, k, hk, hne, A, hA, hp, hr, (H.circle_hulls_of_reverse P hj hg hk hA hr).2 ho⟩

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
