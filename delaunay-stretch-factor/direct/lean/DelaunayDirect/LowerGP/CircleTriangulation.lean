module

public import DelaunayDirect.LowerGP.CircleSides
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

namespace Face

variable {ι : Type*} {s : ι → Site} {F : Face ι} {y : Point}

theorem exists_side_of_mem_frontier (hc : (F.map s).Clockwise)
    (hy : y ∈ frontier (F.map s).hull) :
    ∃ G ∈ F.sides, y ∈ segment ℝ (s G.src).point (s G.dst).point := by
  by_contra! hoff
  exact hy.2 ((mem_interior_triangle_iff_of_off hc (hoff F (by simp [sides]))
    (hoff F.rot (by simp [sides])) (hoff F.rot.rot (by simp [sides]))).mpr
      ((isCompact_hull _).isClosed.frontier_subset hy))

theorem exists_left_side_of_notMem_hull (hc : (F.map s).Clockwise)
    (hy : y ∉ (F.map s).hull) :
    ∃ G ∈ F.sides, 0 < orient (s G.src).point (s G.dst).point y := by
  by_contra! hr
  exact hy ((mem_triangle_iff hc).mpr ⟨hr F (by simp [sides]), hr F.rot (by simp [sides]),
    hr F.rot.rot (by simp [sides])⟩)

end Face

private theorem convex_left_with_eq (a b : Point) {C : Set Point} (hc : Convex ℝ C) :
    Convex ℝ {y | 0 ≤ orient a b y ∧ (orient a b y = 0 → y ∈ C)} := by
  apply convex_iff_openSegment_subset.mpr
  rintro p ⟨hp, ep⟩ q ⟨hq, eq⟩ y hy
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hy
  have hl := mul_nonneg (sub_nonneg.mpr ht'.le) hp
  have hr := mul_nonneg ht.le hq
  simp only [mem_ofPred_eq, orient_lineMap]
  refine ⟨add_nonneg hl hr, fun he => ?_⟩
  obtain ⟨hp', hq'⟩ := (add_eq_zero_iff_of_nonneg hl hr).mp he
  exact hc.lineMap_mem (ep ((mul_eq_zero.mp hp').resolve_left (sub_pos.mpr ht').ne'))
    (eq ((mul_eq_zero.mp hq').resolve_left ht.ne')) ⟨ht.le, ht'.le⟩

namespace RhombusSort

variable {n : ℕ} {S : CoreStrip n} (D : RhombusSort S)

abbrev movedFace (x : D.Vertex → Point) (j : Fin D.faces.length) : Face Site :=
  (D.faces.get j).map (D.withPoints x)

theorem isCompact_circleHull (i : Fin D.faces.length) (x : D.Vertex → Point) :
    IsCompact (D.circleHull i x) :=
  ((D.circleVertices i).toFinite.image x).isCompact_convexHull ℝ

variable {D} {i j k : Fin D.faces.length} {x : D.Vertex → Point} {y : Point}
    {u v : D.Vertex}

theorem CircleOrder.mem_segment_iff_orient_eq_zero (P : D.CircleOrder i x)
    (hu : u ∈ D.circleVertices i) (hv : v ∈ D.circleVertices i) (hne : u ≠ v)
    (hy : y ∈ D.circleHull i x) :
    y ∈ segment ℝ (x u) (x v) ↔ orient (x u) (x v) y = 0 := by
  refine ⟨orient_eq_zero_of_mem_segment, fun he => ?_⟩
  have ext {a : D.Vertex} (ha : a ∈ D.circleVertices i) :
      x a ∈ (D.circleHull i x).extremePoints ℝ := by
    rw [circleHull, P.extremePoints]
    exact mem_image_of_mem x ha
  obtain ⟨hu', eu⟩ := mem_extremePoints_iff_forall_segment.mp (ext hu)
  obtain ⟨hv', ev⟩ := mem_extremePoints_iff_forall_segment.mp (ext hv)
  have hn := P.injOn.ne hu hv hne
  rcases (orient_eq_zero_iff_collinear.mp he).wbtw_or_wbtw_or_wbtw with h | h | h
  · rw [(ev _ hu' _ hy h.mem_segment).resolve_left hn]
    exact right_mem_segment ..
  · exact h.symm.mem_segment
  · rw [(eu _ hy _ hv' h.mem_segment).resolve_right hn.symm]
    exact left_mem_segment ..

namespace Sorted

variable {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem movedFace_clockwise (P : D.CircleOrder i x) (hj : j ∈ D.equalityFaces i) :
    (D.movedFace x j).Clockwise :=
  H.clockwise_of_circleOrder P hj (by simp [Face.sides])

theorem vertex_mem_movedFace_hull_iff (P : D.CircleOrder i x) (hj : j ∈ D.equalityFaces i)
    (hu : u ∈ D.circleVertices i) :
    x u ∈ (D.movedFace x j).hull ↔ u ∈ D.faceVertices j := by
  rw [moved_face_hull_eq_convexHull]
  exact P.mem_convexHull_iff (H.mem_equalityFaces_iff_faceVertices_subset.mp hj) hu

theorem mem_interior_biUnion_movedFace_hulls (P : D.CircleOrder i x)
    (hj : j ∈ D.equalityFaces i) (hy : y ∈ (D.movedFace x j).hull)
    (hi : y ∈ interior (D.circleHull i x)) :
    y ∈ interior (⋃ k ∈ D.equalityFaces i, (D.movedFace x k).hull) := by
  have sub (k : Fin D.faces.length) (hk : k ∈ D.equalityFaces i) :
      (D.movedFace x k).hull ⊆ ⋃ l ∈ D.equalityFaces i, (D.movedFace x l).hull :=
    subset_biUnion_of_mem (u := fun l => (D.movedFace x l).hull) hk
  by_cases ht : y ∈ interior (D.movedFace x j).hull
  · exact interior_mono (sub j hj) ht
  obtain ⟨G, hg, hs⟩ := Face.exists_side_of_mem_frontier (H.movedFace_clockwise P hj)
    ((mem_frontier_iff_notMem_interior hy).mpr ht)
  obtain ⟨_, k, hk, _, _, _, _, _, hm⟩ := H.circle_neighbor_of_mem_interior P hj hg hs hi
  exact interior_mono (union_subset (sub j hj) (sub k hk)) hm

theorem circleHull_eq_biUnion_movedFace_hulls (P : D.CircleOrder i x) :
    D.circleHull i x = ⋃ j ∈ D.equalityFaces i, (D.movedFace x j).hull := by
  let U := ⋃ j ∈ D.equalityFaces i, (D.movedFace x j).hull
  have hclosed : IsClosed U :=
    (D.equalityFaces i).toFinite.isClosed_biUnion fun _ _ => (Face.isCompact_hull _).isClosed
  have sub : U ⊆ D.circleHull i x :=
    iUnion₂_subset fun _ hj => H.moved_face_hull_subset_circleHull x hj
  have hi : i ∈ D.equalityFaces i := rfl
  obtain ⟨z, hz⟩ := (H.movedFace_clockwise P hi).interior_hull_nonempty
  have hU : z ∈ interior U := interior_mono (subset_biUnion_of_mem hi) hz
  have hC : z ∈ interior (D.circleHull i x) := interior_mono sub hU
  have hc : Convex ℝ (D.circleHull i x) := convex_convexHull ℝ _
  have cover : interior (D.circleHull i x) ⊆ interior U := by
    refine hc.interior.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨z, hC, hU⟩ ?_
    rintro y ⟨hy, hy'⟩
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.mp (closure_minimal interior_subset hclosed hy)
    exact H.mem_interior_biUnion_movedFace_hulls P hj hm hy'
  refine Subset.antisymm ?_ sub
  have hcl := closure_minimal (cover.trans interior_subset) hclosed
  rwa [hc.closure_interior_eq_closure_of_nonempty_interior ⟨z, hC⟩,
    (D.isCompact_circleHull i x).isClosed.closure_eq] at hcl

theorem mem_circleHull_iff_exists_movedFace (P : D.CircleOrder i x) :
    y ∈ D.circleHull i x ↔ ∃ j ∈ D.equalityFaces i, y ∈ (D.movedFace x j).hull := by
  simp only [H.circleHull_eq_biUnion_movedFace_hulls P, mem_iUnion₂, exists_prop]

theorem exists_separating_circle_side (hj : j ∈ D.equalityFaces i)
    (hk : k ∈ D.equalityFaces i) (hne : j ≠ k) :
    ∃ G ∈ (D.faces.get j).sides, ∀ y ∈ ((D.faces.get k).map D.site).hull,
      0 ≤ orient (D.site G.src).point (D.site G.dst).point y := by
  have ck := (H.built.ok.1 _ (D.faces.get_mem k)).1
  obtain ⟨z, hz⟩ := ck.interior_hull_nonempty
  have hd := Set.disjoint_left.mp (H.disjoint_face_interior_hull hne.symm)
  obtain ⟨G, hg, hpos⟩ := Face.exists_left_side_of_notMem_hull
    (H.built.ok.1 _ (D.faces.get_mem j)).1 (hd hz)
  obtain ⟨ha, hb⟩ := H.circle_side_endpoints hj hg
  have hG := H.built.clockwise_of_mem_faceSides (mem_faceSides_of_mem_sides (D.faces.get_mem j) hg)
  have hab : G.src ≠ G.dst := fun e =>
    hG.src_point_ne_dst_point (congrArg (fun t => (D.site t).point) e)
  let f := orient (D.site G.src).point (D.site G.dst).point
  have cf : Continuous f := continuous_orient ..
  have hc : Convex ℝ ((D.faces.get k).map D.site).hull := convex_convexHull ℝ _
  have hs : interior ((D.faces.get k).map D.site).hull ⊆ {y | 0 ≤ f y} := by
    intro y hy
    change 0 ≤ f y
    refine le_of_not_gt fun hneg => ?_
    obtain ⟨p, hp, he⟩ := hc.interior.isPreconnected.intermediate_value hy hz cf.continuousOn
      (show (0 : ℝ) ∈ Icc (f y) (f z) from ⟨hneg.le, hpos.le⟩)
    have hm := H.moved_face_hull_subset_circleHull (fun t => (D.site t).point) hk
      (interior_subset hp)
    have hseg := ((H.circleOrder_site i).mem_segment_iff_orient_eq_zero ha hb hab hm).mpr he
    apply hd hp
    rw [← Face.hull_map_eq_of_mem_sides hg D.site]
    exact (G.map D.site).segment_subset_hull hseg
  have hcl := closure_minimal hs (isClosed_le continuous_const cf)
  rw [ck.closure_interior_hull] at hcl
  exact ⟨G, hg, fun _ hy => hcl hy⟩

theorem exists_separating_moved_side (P : D.CircleOrder i x) (hj : j ∈ D.equalityFaces i)
    (hk : k ∈ D.equalityFaces i) (hne : j ≠ k) :
    ∃ G ∈ (D.faces.get j).sides, ∀ y ∈ (D.movedFace x k).hull,
      0 ≤ orient (x G.src) (x G.dst) y ∧ (orient (x G.src) (x G.dst) y = 0 →
        y ∈ convexHull ℝ (x '' (D.faceVertices j ∩ D.faceVertices k))) := by
  obtain ⟨G, hg, hs⟩ := H.exists_separating_circle_side hj hk hne
  obtain ⟨ha, hb⟩ := H.circle_side_endpoints hj hg
  have hab : G.src ≠ G.dst := fun e =>
    (H.clockwise_of_circleOrder P hj hg).src_point_ne_dst_point (congrArg x e)
  refine ⟨G, hg, ?_⟩
  rw [moved_face_hull_eq_convexHull]
  refine Set.subset_def.mp (convexHull_min ?_ (convex_left_with_eq _ _ (convex_convexHull ℝ _)))
  rintro _ ⟨u, hu, rfl⟩
  have huc := H.mem_equalityFaces_iff_faceVertices_subset.mp hk hu
  refine ⟨le_of_not_gt fun ht => (hs _ (site_mem_face_hull_of_incident hu)).not_gt
    ((P.orient_neg_iff ha hb huc).mp ht), fun he => ?_⟩
  refine subset_convexHull ℝ _ ⟨u, ⟨?_, hu⟩, rfl⟩
  rw [mem_faceVertices_iff, mem_incidentFaces_iff_of_mem_sides hg]
  by_contra! hn
  exact P.orient_ne_zero ha hb huc hab hn.1.symm hn.2.1.symm he

theorem movedFace_hull_inter (P : D.CircleOrder i x) (hj : j ∈ D.equalityFaces i)
    (hk : k ∈ D.equalityFaces i) :
    (D.movedFace x j).hull ∩ (D.movedFace x k).hull =
      convexHull ℝ (x '' (D.faceVertices j ∩ D.faceVertices k)) := by
  rcases eq_or_ne j k with rfl | hne
  · rw [inter_self, inter_self, moved_face_hull_eq_convexHull]
  obtain ⟨G, hg, hs⟩ := H.exists_separating_moved_side P hj hk hne
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy, hz⟩
    rw [← Face.hull_map_eq_of_mem_sides hg (D.withPoints x)] at hy
    have hle := (triangle_support (H.clockwise_of_circleOrder P hj hg) hy).1
    exact (hs y hz).2 (hle.antisymm (hs y hz).1)
  · rw [moved_face_hull_eq_convexHull, moved_face_hull_eq_convexHull]
    exact subset_inter (convexHull_mono (image_mono inter_subset_left))
      (convexHull_mono (image_mono inter_subset_right))

theorem movedFace_hulls_of_hinge (P : D.CircleOrder i x) (hj : j ∈ D.equalityFaces i)
    (hk : k ∈ D.equalityFaces i) {J : Hinge D.Vertex} (hJ : J ∈ D.hinges)
    (hjk : D.HingeBetween j k J) :
    (D.movedFace x j).hull ∩ (D.movedFace x k).hull =
        segment ℝ (x J.before.src) (x J.before.dst) ∧
      openSegment ℝ (x J.before.src) (x J.before.dst) ⊆
        interior ((D.movedFace x j).hull ∪ (D.movedFace x k).hull) := by
  have hr := (H.built.ok.2.1 J hJ).1
  rcases hjk with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact H.circle_hulls_of_reverse P hj ha hk hb hr
  · rw [inter_comm, union_comm]
    exact H.circle_hulls_of_reverse P hk ha hj hb hr

theorem mem_movedFace_hull_inter_iff (P : D.CircleOrder i x) (hj : j ∈ D.equalityFaces i)
    (hk : k ∈ D.equalityFaces i) (hne : j ≠ k) :
    y ∈ (D.movedFace x j).hull ∩ (D.movedFace x k).hull ↔
      y ∈ x '' (D.faceVertices j ∩ D.faceVertices k) ∨
        ∃ J ∈ D.hinges, D.HingeBetween j k J ∧
          y ∈ openSegment ℝ (x J.before.src) (x J.before.dst) := by
  constructor
  · intro hy
    rw [H.movedFace_hull_inter P hj hk] at hy
    rcases (D.faceVertices j ∩ D.faceVertices k).subsingleton_or_nontrivial with hs | ht
    · exact .inl (convexHull_min (Subset.refl _) (hs.image x).convex hy)
    obtain ⟨J, hJ, hjk⟩ := (H.nontrivial_faceVertices_inter_iff hne).mp ht
    rw [H.faceVertices_inter_of_hinge hJ hjk, image_pair] at hy ⊢
    rw [convexHull_pair, ← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff] at hy
    rcases hy with rfl | rfl | ho
    · exact .inl (mem_insert ..)
    · exact .inl (mem_insert_of_mem _ rfl)
    · exact .inr ⟨J, hJ, hjk, ho⟩
  · rintro (hv | ⟨J, hJ, hjk, ho⟩)
    · rw [H.movedFace_hull_inter P hj hk]
      exact subset_convexHull ℝ _ hv
    · rw [(H.movedFace_hulls_of_hinge P hj hk hJ hjk).1]
      exact openSegment_subset_segment ℝ _ _ ho

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
