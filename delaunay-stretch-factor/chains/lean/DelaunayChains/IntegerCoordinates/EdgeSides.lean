import DelaunayChains.IntegerCoordinates.EdgeIncidences

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {S : Finset Pt} {u v : S} {T : Triangle} {K : Set Pt} {a b m : Pt}
  {f : Pt →L[ℝ] ℝ} {r : ℝ}

def MeetsSide (f : Pt →L[ℝ] ℝ) (a : Pt) (K : Set Pt) : Prop := ∃ z ∈ K, f a < f z

theorem not_meetsSide_iff (hf : f ≠ 0) :
    ¬ MeetsSide f a (convexHull ℝ (S : Set Pt)) ↔ Supports S a f :=
  ⟨fun hn => ⟨hf, fun z hz => le_of_not_gt fun h => hn ⟨z, hz, h⟩⟩,
    fun hs ⟨z, hz, h⟩ => h.not_ge (hs.2 z hz)⟩

theorem MeetsSide.near (h : MeetsSide f a K) (hc : Convex ℝ K) (hm : m ∈ K)
    (he : f m = f a) (hr : 0 < r) :
    ∃ z ∈ K, z ∈ Metric.ball m r ∧ f a < f z := by
  obtain ⟨w, hw, hlt⟩ := h
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp
    (segment_subset_closure_openSegment (left_mem_segment ℝ m w)) r hr
  have hseg : f z ∈ openSegment ℝ (f m) (f w) :=
    image_openSegment ℝ f.toLinearMap.toAffineMap m w ▸ ⟨z, hz, rfl⟩
  rw [he] at hseg
  exact ⟨z, hc.openSegment_subset hm hw hz, Metric.mem_ball.mpr ((dist_comm z m).trans_lt hdist),
    (openSegment_subset_Ioo hlt hseg).1⟩

theorem third_vertex (hne : a ≠ b) (ha : a ∈ T.vertices) (hb : b ∈ T.vertices) :
    ∃ w : Pt, (T.vertices : Set Pt) = {w, a, b} := by
  have hs : ({a, b} : Finset Pt) ⊆ T.vertices := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨w, hw⟩ := card_eq_one.mp (show (T.vertices \ {a, b}).card = 1 by
    rw [card_sdiff_of_subset hs, T.card_vertices, card_pair_eq_two_iff.mpr hne])
  exact ⟨w, by rw [← sdiff_union_of_subset hs, hw, singleton_union, coe_insert, coe_insert,
    coe_singleton]⟩

theorem meetsSide_triangle_iff {w : Pt} (he : (T.vertices : Set Pt) = {w, a, b})
    (hab : f b = f a) : MeetsSide f a T.region ↔ f a < f w := by
  refine ⟨?_, fun h => ⟨w, T.vertex_mem_region (show w ∈ (T.vertices : Set Pt) by simp [he]), h⟩⟩
  rintro ⟨z, hz, hlt⟩
  by_contra! hle
  have hs : T.region ⊆ {p | f p ≤ f a} := by
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear (f a))
    rw [he]
    exact Set.insert_subset_iff.mpr ⟨hle, Set.pair_subset (le_refl (f a)) hab.le⟩
  exact hlt.not_ge (hs hz)

variable (D : DelaunayTriangulation S)

theorem edgeFace_meetsSide_iff (ht : T ∈ edgeFaces D s(u, v)) (hf : f ≠ 0)
    (he : f v.val = f u.val) : MeetsSide f u.val T.region ↔ ¬ MeetsSide (-f) u.val T.region := by
  obtain ⟨_, huv, hu, hv⟩ := (mem_edgeFaces D).mp ht
  obtain ⟨w, hw⟩ := third_vertex (Subtype.coe_ne_coe.mpr huv) hu hv
  constructor
  · rw [meetsSide_triangle_iff hw he, meetsSide_triangle_iff hw (congrArg Neg.neg he :
      (-f) v.val = (-f) u.val)]
    exact fun h h' => h.not_gt (neg_lt_neg_iff.mp h')
  intro hn
  obtain ⟨c, hc⟩ := region_interior_nonempty T
  have hs : Supports T.vertices u.val (-f) := (not_meetsSide_iff (neg_ne_zero.mpr hf)).mp hn
  exact ⟨c, interior_subset hc, neg_lt_neg_iff.mp (hs.lt_of_interior hc)⟩

theorem edgeFaces_near_midpoint (huv : D.graph.Adj u v) :
    ∃ r > 0, ∀ z ∈ Metric.ball (midpoint ℝ u.val v.val) r,
      ∀ T ∈ D.triangles, z ∈ T.region → T ∈ edgeFaces D s(u, v) := by
  let A := ⋃ T ∈ D.triangles \ edgeFaces D s(u, v), T.region
  have ha : IsClosed A := isClosed_biUnion_finset fun T _ => T.isClosed_region
  have hm : midpoint ℝ u.val v.val ∈ Aᶜ := by
    intro h
    obtain ⟨T, ht, hz⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
    exact hn ((mem_edgeFaces_iff_midpoint D huv).mpr ⟨ht, hz⟩)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ha.isOpen_compl _ hm
  refine ⟨r, hr, fun z hz T ht hzt => ?_⟩
  by_contra hn
  exact hsub hz (Set.mem_iUnion₂.mpr ⟨T, mem_sdiff.mpr ⟨ht, hn⟩, hzt⟩)

theorem existsUnique_edgeFace_onSide (huv : D.graph.Adj u v) (he : f v.val = f u.val)
    (h : MeetsSide f u.val (convexHull ℝ (S : Set Pt))) :
    ∃! T, T ∈ edgeFaces D s(u, v) ∧ MeetsSide f u.val T.region := by
  let m := midpoint ℝ u.val v.val
  let H := convexHull ℝ (S : Set Pt)
  have hc : Convex ℝ H := convex_convexHull ..
  have hm : m ∈ H := segment_subset_convexHull u.property v.property (midpoint_mem_segment ..)
  have hs : segment ℝ u.val v.val ⊆ {z | f z = f u.val} :=
    (convex_hyperplane f.toLinearMap.isLinear (f u.val)).segment_subset rfl he
  have hf : f m = f u.val := hs (midpoint_mem_segment ..)
  obtain ⟨r, hr, hnear⟩ := edgeFaces_near_midpoint D huv
  let A := H ∩ Metric.ball m r ∩ {z | f u.val < f z}
  have hA : Convex ℝ A :=
    (hc.inter (convex_ball m r)).inter (convex_halfSpace_gt f.toLinearMap.isLinear _)
  obtain ⟨p, hp, hpr, hfp⟩ := h.near hc hm hf hr
  obtain ⟨T, ht, hpt⟩ := D.cover p hp
  have hit := hnear p hpr T ht hpt
  refine ⟨T, ⟨hit, p, hpt, hfp⟩, ?_⟩
  rintro U ⟨hiu, hU⟩
  by_contra hne
  obtain ⟨hu, hmu⟩ := (mem_edgeFaces_iff_midpoint D huv).mp hiu
  obtain ⟨q, hq, hqr, hfq⟩ := hU.near (convex_convexHull ℝ _) hmu hf hr
  have hqh : q ∈ H := convexHull_mono (coe_subset.mpr (D.vertices_subset U hu)) hq
  let B := ⋃ V ∈ D.triangles.erase T, V.region
  have hB : IsClosed B := isClosed_biUnion_finset fun V _ => V.isClosed_region
  have cover : A ⊆ T.region ∪ B := by
    intro z hz
    obtain ⟨V, hv, hzv⟩ := D.cover z hz.1.1
    by_cases heq : V = T
    · exact .inl (heq ▸ hzv)
    exact .inr (Set.mem_iUnion₂.mpr ⟨V, mem_erase.mpr ⟨heq, hv⟩, hzv⟩)
  obtain ⟨z, ⟨⟨_, hzr⟩, hfz⟩, hzt, hzb⟩ := isPreconnected_closed_iff.mp hA.isPreconnected
    _ _ T.isClosed_region hB cover ⟨p, ⟨⟨hp, hpr⟩, hfp⟩, hpt⟩
    ⟨q, ⟨⟨hqh, hqr⟩, hfq⟩, Set.mem_iUnion₂.mpr ⟨U, mem_erase.mpr ⟨hne, hu⟩, hq⟩⟩
  obtain ⟨V, hv, hzv⟩ := Set.mem_iUnion₂.mp hzb
  obtain ⟨hne', hv⟩ := mem_erase.mp hv
  have hz : z ∈ segment ℝ u.val v.val := by
    rw [← edgeFaces_inter D (hnear z hzr V hv hzv) hit hne']
    exact ⟨hzv, hzt⟩
  exact (show f u.val < f z from hfz).ne' (hs hz)

end DelaunayChains.IntegerCoordinates
