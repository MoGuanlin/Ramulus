module

public import DelaunayDirect.LowerGP.VertexCoverage
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Equiv.Set

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

theorem Face.Clockwise.src_point_ne_dst_point {G : Face Site} (hc : G.Clockwise) :
    G.src.point ≠ G.dst.point := by
  intro he
  simp [Clockwise, orient, he, det₂] at hc

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {G : Face D.Vertex} {i : Fin D.faces.length} {u : D.Vertex} {x : Point}

def sitePoints (D : RhombusSort S) : Finset Point :=
  (Set.finite_range fun u => (D.site u).point).toFinset

theorem coe_sitePoints (D : RhombusSort S) :
    (D.sitePoints : Set Point) = Set.range fun u => (D.site u).point :=
  Set.Finite.coe_toFinset _

theorem mem_incidentFaces_iff_of_mem_sides (hg : G ∈ (D.faces.get i).sides) :
    i ∈ D.incidentFaces u ↔ u = G.src ∨ u = G.dst ∨ u = G.apex := by
  rw [incidentFaces, mem_ofPred_eq, ← Face.sides_eq_of_mem_sides hg]
  simp [Face.sides, Face.rot, eq_comm]

namespace Built

variable (B : Built h k D)
include B

theorem incidentFaces_nonempty (u : D.Vertex) : (D.incidentFaces u).Nonempty := by
  obtain ⟨G, hg, hs⟩ := B.exists_faceSide_src u
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
  exact ⟨i, G, hi, hs⟩

theorem face_points_injOn (i : Fin D.faces.length) :
    InjOn (fun u => (D.site u).point) {u | i ∈ D.incidentFaces u} := by
  rintro u ⟨G, hg, rfl⟩ v hv he
  have hc := B.clockwise_of_mem_faceSides (mem_faceSides_of_mem_sides (D.faces.get_mem i) hg)
  rcases (mem_incidentFaces_iff_of_mem_sides hg).mp hv with rfl | rfl | rfl
  · rfl
  · exact (hc.src_point_ne_dst_point he).elim
  · exact (hc.rot.rot.src_point_ne_dst_point he.symm).elim

theorem mem_frontier_face_hull_iff (i : Fin D.faces.length) :
    x ∈ frontier ((D.faces.get i).map D.site).hull ↔
      ∃ G ∈ (D.faces.get i).sides, x ∈ segment ℝ (D.site G.src).point (D.site G.dst).point := by
  have hi := D.faces.get_mem i
  constructor
  · intro hx
    have hm := (Face.isCompact_hull _).isClosed.frontier_subset hx
    by_contra! hoff
    exact hx.2 ((mem_interior_triangle_iff_of_off (B.ok.1 _ hi).1
      (hoff (D.faces.get i) (by simp [Face.sides]))
      (hoff (D.faces.get i).rot (by simp [Face.sides]))
      (hoff (D.faces.get i).rot.rot (by simp [Face.sides]))).mpr hm)
  · rintro ⟨G, hg, hx⟩
    rw [← Face.hull_map_eq_of_mem_sides hg D.site]
    exact (B.clockwise_of_mem_faceSides
      (mem_faceSides_of_mem_sides hi hg)).segment_subset_frontier_hull hx

end Built

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem site_point_injective : Function.Injective fun u => (D.site u).point := by
  intro u v huv
  change (D.site u).point = (D.site v).point at huv
  by_cases hu : u ∈ D.boundary.map Face.src
  · have hf := H.site_mem_frontier_boundaryHull_iff.mpr hu
    rw [huv] at hf
    exact H.boundary_injOn hu (H.site_mem_frontier_boundaryHull_iff.mp hf) huv
  · obtain ⟨i, hi⟩ := H.built.incidentFaces_nonempty v
    have hm := site_mem_face_hull_of_incident hi
    rw [← huv] at hm
    exact H.built.face_points_injOn i
      ((H.site_mem_face_hull_iff_of_notMem_boundary hu i).mp hm) hi huv

def vertexEquiv : D.Vertex ≃ D.sitePoints :=
  (Equiv.ofInjective _ H.site_point_injective).trans (Set.finite_range _).subtypeEquivToFinset

@[simp] theorem coe_vertexEquiv (u : D.Vertex) :
    (H.vertexEquiv u : Point) = (D.site u).point := rfl

theorem card_sitePoints : D.sitePoints.card = Fintype.card D.Vertex :=
  (Fintype.card_coe D.sitePoints).symm.trans (Fintype.card_congr H.vertexEquiv.symm)

theorem convexHull_sitePoints :
    convexHull ℝ (D.sitePoints : Set Point) = boundaryHull D.site D.boundary := by
  rw [coe_sitePoints]
  exact Subset.antisymm
    (convexHull_min (range_subset_iff.mpr H.site_mem_boundaryHull) (convex_boundaryHull ..))
    (convexHull_mono (image_subset_range _ _))

theorem boundary_segment_subset_frontier (hg : G ∈ D.boundary) :
    segment ℝ (D.site G.src).point (D.site G.dst).point ⊆
      frontier (boundaryHull D.site D.boundary) := by
  rw [H.frontier_eq_iUnion_steps]
  exact subset_iUnion₂_of_subset G hg Subset.rfl

theorem site_notMem_openSegment (hg : G ∈ D.faceSides) (u : D.Vertex) :
    (D.site u).point ∉ openSegment ℝ (D.site G.src).point (D.site G.dst).point := by
  rcases H.built.mem_faceSides_iff.mp hg with hb | ⟨J, hj, hside⟩
  · intro hx
    have hf := H.boundary_segment_subset_frontier hb (openSegment_subset_segment ℝ _ _ hx)
    exact H.boundary_notMem_openSegment hb (H.site_mem_frontier_boundaryHull_iff.mp hf) hx
  · rcases hside with rfl | rfl
    · exact H.site_notMem_hinge_openSegment hj u
    · have hedge := (H.built.ok.2.1 J hj).1
      have hs : J.after.src = J.before.dst := congrArg Prod.fst hedge
      have hd : J.after.dst = J.before.src := congrArg Prod.snd hedge
      rw [hs, hd, openSegment_symm]
      exact H.site_notMem_hinge_openSegment hj u

theorem site_mem_segment_iff (hg : G ∈ D.faceSides) (u : D.Vertex) :
    (D.site u).point ∈ segment ℝ (D.site G.src).point (D.site G.dst).point ↔
      u = G.src ∨ u = G.dst := by
  rw [← insert_endpoints_openSegment, mem_insert_iff, mem_insert_iff,
    or_iff_left (H.site_notMem_openSegment hg u)]
  exact or_congr H.site_point_injective.eq_iff H.site_point_injective.eq_iff

theorem consecutive (hg : G ∈ D.faceSides) :
    Consecutive (H.vertexEquiv G.src) (H.vertexEquiv G.dst) := by
  have hn := (H.built.clockwise_of_mem_faceSides hg).src_point_ne_dst_point
  refine ⟨fun e => hn (congrArg Subtype.val e), fun z hz => ?_⟩
  obtain ⟨u, rfl⟩ := H.vertexEquiv.surjective z
  apply H.site_notMem_openSegment hg u
  rw [openSegment_eq_image_lineMap]
  exact hz.mem_image_Ioo

theorem site_notMem_face_interior (u : D.Vertex) (i : Fin D.faces.length) :
    (D.site u).point ∉ interior ((D.faces.get i).map D.site).hull := by
  obtain ⟨G, hg, rfl⟩ := H.built.exists_faceSide_src u
  exact fun hx => H.face_interior_subset_offSides i hx G hg (left_mem_segment ..)

theorem site_mem_face_hull_iff (u : D.Vertex) (i : Fin D.faces.length) :
    (D.site u).point ∈ ((D.faces.get i).map D.site).hull ↔ i ∈ D.incidentFaces u := by
  refine ⟨fun hm => ?_, site_mem_face_hull_of_incident⟩
  have hf := (mem_frontier_iff_notMem_interior hm).mpr (H.site_notMem_face_interior u i)
  obtain ⟨G, hg, hx⟩ := (H.built.mem_frontier_face_hull_iff i).mp hf
  have hs := mem_faceSides_of_mem_sides (D.faces.get_mem i) hg
  exact (mem_incidentFaces_iff_of_mem_sides hg).mpr
    (((H.site_mem_segment_iff hs u).mp hx).imp_right Or.inl)

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
