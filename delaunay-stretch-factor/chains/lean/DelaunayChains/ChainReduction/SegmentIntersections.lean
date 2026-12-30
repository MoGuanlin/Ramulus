module

public import DelaunayChains.ChainReduction.FaceEdges
import Mathlib.Analysis.Convex.Between
import Mathlib.Topology.Perfect

@[expose] public noncomputable section

namespace DelaunayChains
open AffineMap Set

namespace ChainReduction

theorem line_eq_of_nontrivial_inter {u v a b : Pt}
    (h : (segment ℝ u v ∩ segment ℝ a b).Nontrivial) :
    line[ℝ, a, b] = line[ℝ, u, v] := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  have line_eq {x y : Pt} (hp' : p ∈ segment ℝ x y) (hq' : q ∈ segment ℝ x y) :
      line[ℝ, p, q] = line[ℝ, x, y] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_segment_iff_wbtw.mp hp').mem_affineSpan
      (mem_segment_iff_wbtw.mp hq').mem_affineSpan hpq
  exact (line_eq hp.2 hq.2).symm.trans (line_eq hp.1 hq.1)

theorem segment_subset_of_nontrivial_inter {u v a b : Pt} (huv : u ≠ v)
    (ha : a ∉ openSegment ℝ u v) (hb : b ∉ openSegment ℝ u v)
    (h : (segment ℝ u v ∩ segment ℝ a b).Nontrivial) :
    segment ℝ u v ⊆ segment ℝ a b := by
  have hl := line_eq_of_nontrivial_inter h
  have ha' : a ∈ line[ℝ, u, v] := hl ▸ left_mem_affineSpan_pair ℝ a b
  have hb' : b ∈ line[ℝ, u, v] := hl ▸ right_mem_affineSpan_pair ℝ a b
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha'
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb'
  have hs : s ∉ Ioo (0 : ℝ) 1 := fun hw => ha (lineMap_mem_openSegment ℝ u v hw)
  have ht : t ∉ Ioo (0 : ℝ) 1 := fun hw => hb (lineMap_mem_openSegment ℝ u v hw)
  have hmin : min s t ∉ Ioo (0 : ℝ) 1 := by rcases min_choice s t with e | e <;> rwa [e]
  have hmax : max s t ∉ Ioo (0 : ℝ) 1 := by rcases max_choice s t with e | e <;> rwa [e]
  rw [segment_eq_image_lineMap ℝ u v, ← image_segment, segment_eq_Icc'] at h ⊢
  have hinj := lineMap_injective ℝ huv
  rw [← image_inter hinj, image_nontrivial hinj] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_lt
  exact image_mono (Icc_subset_Icc
    (le_of_not_gt fun h₀ => hmin ⟨h₀, hx.2.1.trans_lt (hxy.trans_le hy.1.2)⟩)
    (le_of_not_gt fun h₁ => hmax ⟨hx.1.1.trans_lt (hxy.trans_le hy.2.2), h₁⟩))

end ChainReduction

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S) {u v a b : S} {O O' : Disk}

theorem disjoint_openSegment_sites_of_adj (he : D.graph.Adj a b) :
    Disjoint (openSegment ℝ a.val b.val) (S : Set Pt) := by
  obtain ⟨hne, T, hT, ha, hb⟩ := he
  have hsub : openSegment ℝ a.val b.val ⊆ T.circumdisk.openDisk :=
    openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall (T.on_circle ha))
      (Metric.sphere_subset_closedBall (T.on_circle hb)) (Subtype.coe_ne_coe.mpr hne)
  exact Set.disjoint_left.mpr fun p hp hs => D.empty_disk T hT p hs (hsub hp)

theorem sites_inter_edge (he : D.graph.Adj a b) :
    (S : Set Pt) ∩ segment ℝ a.val b.val = {a.val, b.val} := by
  refine Set.Subset.antisymm ?_ (insert_subset ⟨a.property, left_mem_segment ..⟩
    (singleton_subset_iff.mpr ⟨b.property, right_mem_segment ..⟩))
  rintro p ⟨hp, hp'⟩
  by_contra hn
  exact Set.disjoint_left.mp (D.disjoint_openSegment_sites_of_adj he)
    (mem_openSegment_of_ne_left_right (fun h => hn (.inl h.symm))
      (fun h => hn (.inr h.symm)) hp') hp

theorem segment_inter_edge_subsingleton (huv : u ≠ v)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) (hn : ¬D.graph.Adj u v)
    (he : D.graph.Adj a b) :
    (segment ℝ u.val v.val ∩ segment ℝ a.val b.val).Subsingleton := by
  apply Set.not_nontrivial_iff.mp
  intro h
  have hsub := ChainReduction.segment_subset_of_nontrivial_inter (Subtype.coe_ne_coe.mpr huv)
    (fun ha => Set.disjoint_left.mp hs ha a.property)
    (fun hb => Set.disjoint_left.mp hs hb b.property) h
  obtain ⟨T, hT, ha, hb⟩ := he.2
  have hverts : {a.val, b.val} ⊆ (T.vertices : Set Pt) :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  rw [← D.sites_inter_edge he] at hverts
  exact hn ⟨huv, T, hT, hverts ⟨u.property, hsub (left_mem_segment ..)⟩,
    hverts ⟨v.property, hsub (right_mem_segment ..)⟩⟩

theorem segment_inter_faceEdge_subsingleton (huv : u ≠ v)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) (hn : ¬D.graph.Adj u v)
    (hO : O ∈ D.circumdisks) {p q : Pt} (he : O.IsFaceEdge S p q) :
    (segment ℝ u.val v.val ∩ segment ℝ p q).Subsingleton := by
  exact D.segment_inter_edge_subsingleton huv hs hn (D.adj_of_faceEdge hO he)

theorem segment_inter_faces_subsingleton (huv : u ≠ v)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) (hn : ¬D.graph.Adj u v)
    (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks) (hne : O ≠ O') :
    ((segment ℝ u.val v.val ∩ O.face S) ∩ (segment ℝ u.val v.val ∩ O'.face S)).Subsingleton := by
  rw [inter_inter_inter_comm, inter_self]
  rcases D.face_inter_face_cases hO hO' hne with hd | ⟨p, _, h⟩ | ⟨a, b, he, _, h⟩
  · rw [Set.disjoint_iff_inter_eq_empty.mp hd, inter_empty]
    exact subsingleton_empty
  · rw [h]
    exact Set.Subsingleton.inter_singleton
  · rw [h]
    exact D.segment_inter_faceEdge_subsingleton huv hs hn hO he

def crossedDisks (u v : S) : Finset Disk := by
  classical
  exact D.circumdisks.filter fun O => (segment ℝ u.val v.val ∩ O.face S).Nontrivial

theorem mem_crossedDisks :
    O ∈ D.crossedDisks u v ↔
      O ∈ D.circumdisks ∧ (segment ℝ u.val v.val ∩ O.face S).Nontrivial := by
  classical
  exact Finset.mem_filter

open Filter
open scoped Topology

theorem crossed_face_cover (huv : u ≠ v) {p : Pt} (hp : p ∈ segment ℝ u.val v.val) :
    ∃ O ∈ D.crossedDisks u v, p ∈ O.face S := by
  have hnt : (segment ℝ u.val v.val).Nontrivial :=
    ⟨_, left_mem_segment .., _, right_mem_segment .., Subtype.coe_ne_coe.mpr huv⟩
  have hacc := (convex_segment _ _).isPreconnected.preperfect_of_nontrivial hnt p hp
  have hfreq : ∃ᶠ q in 𝓝 p, ∃ O ∈ D.circumdisks,
      q ≠ p ∧ q ∈ segment ℝ u.val v.val ∩ O.face S := by
    refine (accPt_iff_frequently.mp hacc).mono ?_
    rintro q ⟨hne, hq⟩
    obtain ⟨O, hO, hf⟩ := D.face_cover (segment_subset_convexHull u.property v.property hq)
    exact ⟨O, hO, hne, hq, hf⟩
  obtain ⟨O, hO, hnear⟩ := (frequently_exists_finset D.circumdisks).mp hfreq
  have hf : p ∈ O.face S := (hnear.mono fun _ h => h.2.2).mem_of_closed (O.isClosed_face S)
  obtain ⟨q, hne, hq⟩ := hnear.exists
  exact ⟨O, D.mem_crossedDisks.mpr ⟨hO, q, hq, p, ⟨hp, hf⟩, hne⟩, hf⟩

theorem crossedDisks_nonempty (huv : u ≠ v) : (D.crossedDisks u v).Nonempty := by
  obtain ⟨O, hO, _⟩ := D.crossed_face_cover huv (left_mem_segment ..)
  exact ⟨O, hO⟩

theorem iUnion_crossed_faces (huv : u ≠ v) :
    (⋃ O ∈ D.crossedDisks u v, segment ℝ u.val v.val ∩ O.face S) = segment ℝ u.val v.val := by
  refine Set.Subset.antisymm (iUnion₂_subset_iff.mpr fun _ _ => inter_subset_left) ?_
  intro p hp
  obtain ⟨O, hO, hf⟩ := D.crossed_face_cover huv hp
  exact mem_iUnion₂.mpr ⟨O, hO, hp, hf⟩

end DelaunayTriangulation

namespace Disk

variable (O : Disk) {S : Finset Pt} (u v : S)

def faceParams : Set ℝ := Icc 0 1 ∩ lineMap u.val v.val ⁻¹' O.face S

theorem image_faceParams :
    lineMap u.val v.val '' O.faceParams u v = segment ℝ u.val v.val ∩ O.face S := by
  rw [faceParams, image_inter_preimage, segment_eq_image_lineMap]

theorem isCompact_faceParams : IsCompact (O.faceParams u v) :=
  isCompact_Icc.inter_right ((O.isClosed_face S).preimage lineMap_continuous)

theorem convex_faceParams : Convex ℝ (O.faceParams u v) :=
  (convex_Icc _ _).inter ((O.convex_face S).affine_preimage _)

theorem faceParams_eq_Icc (h : (O.faceParams u v).Nonempty) :
    O.faceParams u v = Icc (sInf (O.faceParams u v)) (sSup (O.faceParams u v)) :=
  eq_Icc_of_connected_compact ⟨h, (O.convex_faceParams u v).isPreconnected⟩
    (O.isCompact_faceParams u v)

end Disk

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S) {u v : S} {O : Disk}

theorem faceParams_nontrivial (hO : O ∈ D.crossedDisks u v) : (O.faceParams u v).Nontrivial := by
  apply nontrivial_of_image (lineMap u.val v.val)
  rw [O.image_faceParams]
  exact (D.mem_crossedDisks.mp hO).2

theorem faceParams_bounds (hO : O ∈ D.crossedDisks u v) :
    0 ≤ sInf (O.faceParams u v) ∧ sInf (O.faceParams u v) < sSup (O.faceParams u v) ∧
      sSup (O.faceParams u v) ≤ 1 := by
  have h := D.faceParams_nontrivial hO
  have hc := O.isCompact_faceParams u v
  obtain ⟨s, hs, t, ht, hst⟩ := h.exists_lt
  exact ⟨(hc.sInf_mem h.nonempty).1.1,
    (csInf_le hc.bddBelow hs).trans_lt (hst.trans_le (le_csSup hc.bddAbove ht)),
    (hc.sSup_mem h.nonempty).1.2⟩

theorem segment_inter_face_eq (hO : O ∈ D.crossedDisks u v) :
    segment ℝ u.val v.val ∩ O.face S =
      segment ℝ (lineMap u.val v.val (sInf (O.faceParams u v)))
        (lineMap u.val v.val (sSup (O.faceParams u v))) := by
  rw [← O.image_faceParams, ← image_segment, segment_eq_Icc (D.faceParams_bounds hO).2.1.le]
  exact congrArg (Set.image (lineMap u.val v.val))
    (O.faceParams_eq_Icc u v (D.faceParams_nontrivial hO).nonempty)

theorem iUnion_faceParams (huv : u ≠ v) :
    (⋃ O ∈ D.crossedDisks u v, O.faceParams u v) = Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (iUnion₂_subset_iff.mpr fun _ _ => inter_subset_left) ?_
  intro t ht
  obtain ⟨O, hO, hf⟩ := D.crossed_face_cover huv (lineMap_mem_segment ℝ _ _ ht)
  exact mem_iUnion₂.mpr ⟨O, hO, ht, hf⟩

theorem pairwise_faceParams (huv : u ≠ v)
    (hs : Disjoint (openSegment ℝ u.val v.val) (S : Set Pt)) (hn : ¬D.graph.Adj u v) :
    (D.crossedDisks u v : Set Disk).Pairwise fun O O' =>
      (O.faceParams u v ∩ O'.faceParams u v).Subsingleton := by
  intro O hO O' hO' hne
  have hinj := lineMap_injective ℝ (Subtype.coe_ne_coe.mpr huv)
  rw [← hinj.subsingleton_image_iff, image_inter hinj, O.image_faceParams, O'.image_faceParams]
  exact D.segment_inter_faces_subsingleton huv hs hn
    (D.mem_crossedDisks.mp hO).1 (D.mem_crossedDisks.mp hO').1 hne

end DelaunayTriangulation
end DelaunayChains
