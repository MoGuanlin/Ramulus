module

public import DelaunayDirect.LowerGP.HingeCoverage
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology

private theorem exists_det_nonpos {ι : Type*} {I : Set ι} (hI : I.Finite) (hne : I.Nonempty)
    (r : ι → Point) (ht : ∀ i ∈ I, ∃ j ∈ I, det₂ (r i) (r j) < 0) (v : Point) :
    ∃ i ∈ I, det₂ (r i) v ≤ 0 := by
  by_contra! hp
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image I (fun i => inner ℝ (r i) v / det₂ (r i) v) hI hne
  obtain ⟨j, hj, hturn⟩ := ht i hi
  have hv : v ≠ 0 := by
    rintro rfl
    simpa [det₂] using hp i hi
  have he : inner ℝ (r j) v * det₂ (r i) v - inner ℝ (r i) v * det₂ (r j) v =
      det₂ (r i) (r j) * inner ℝ v v := by
    simp only [det₂, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
    ring
  apply (hmin j hj).not_gt
  rw [div_lt_div_iff₀ (hp j hj) (hp i hi), ← sub_neg, he]
  exact mul_neg_of_neg_of_pos hturn (real_inner_self_pos.mpr hv)

theorem exists_clockwise_sector {ι : Type*} {I : Set ι} (hI : I.Finite) (hne : I.Nonempty)
    (r s : ι → Point) (ht : ∀ i ∈ I, det₂ (r i) (s i) < 0)
    (hs : ∀ i ∈ I, ∃ j ∈ I, r j = s i) (v : Point) :
    ∃ i ∈ I, det₂ (r i) v ≤ 0 ∧ 0 ≤ det₂ (s i) v := by
  have turn (i) (hi : i ∈ I) : ∃ j ∈ I, det₂ (r i) (r j) < 0 := by
    obtain ⟨j, hj, he⟩ := hs i hi
    exact ⟨j, hj, by simpa only [he] using ht i hi⟩
  obtain ⟨i, hi, hle⟩ := exists_det_nonpos hI hne r turn v
  by_contra hmiss
  let N := {i ∈ I | det₂ (r i) v < 0}
  have next (a) (ha : a ∈ I) (hd : det₂ (r a) v ≤ 0) :
      ∃ b ∈ N, det₂ (r a) (r b) < 0 := by
    obtain ⟨b, hb, he⟩ := hs a ha
    refine ⟨b, ⟨hb, ?_⟩, ?_⟩
    · rw [he]
      exact lt_of_not_ge fun h => hmiss ⟨a, ha, hd, h⟩
    · rw [he]
      exact ht a ha
  obtain ⟨j, hj, _⟩ := next i hi hle
  have hn : N.Finite := hI.sep _
  obtain ⟨a, ha, hd⟩ := exists_det_nonpos hn ⟨j, hj⟩ r (fun b hb => next b hb.1 hb.2.le) (-v)
  rw [det₂_neg_right, neg_nonpos] at hd
  exact ha.2.not_ge hd

namespace Face

def srcSector (G : Face Site) : Set Point :=
  {v | det₂ (G.dst.point - G.src.point) v ≤ 0 ∧ 0 ≤ det₂ (G.apex.point - G.src.point) v}

theorem Clockwise.eventually_mem_hull_iff_mem_srcSector {G : Face Site} (hG : G.Clockwise) :
    ∀ᶠ x in 𝓝 G.src.point, x ∈ G.hull ↔ x - G.src.point ∈ G.srcSector := by
  have ho : ∀ᶠ x in 𝓝 G.src.point, orient G.dst.point G.apex.point x < 0 :=
    (isOpen_lt (continuous_orient _ _) continuous_const).mem_nhds hG.rot
  filter_upwards [ho] with x hx
  rw [hull, mem_triangle_iff hG, and_iff_right hx.le, orient_swap_left G.src.point G.apex.point,
    neg_nonpos]
  rfl

end Face

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S} {u : D.Vertex}
    {G : Face D.Vertex} {i : Fin D.faces.length}

def outgoingSides (D : RhombusSort S) (u : D.Vertex) : Set (Face D.Vertex) :=
  {G | G ∈ D.faceSides ∧ G.src = u}

theorem finite_outgoingSides (D : RhombusSort S) (u : D.Vertex) : (D.outgoingSides u).Finite :=
  D.faceSides.finite_toSet.sep _

def incidentFaces (D : RhombusSort S) (u : D.Vertex) : Set (Fin D.faces.length) :=
  {i | ∃ G ∈ (D.faces.get i).sides, G.src = u}

theorem mem_incidentFaces_iff :
    i ∈ D.incidentFaces u ↔
      u = (D.faces.get i).src ∨ u = (D.faces.get i).dst ∨ u = (D.faces.get i).apex := by
  simp [incidentFaces, Face.sides, Face.rot, eq_comm]

theorem site_mem_face_hull_of_incident (hi : i ∈ D.incidentFaces u) :
    (D.site u).point ∈ ((D.faces.get i).map D.site).hull := by
  obtain ⟨G, hg, rfl⟩ := hi
  rw [← Face.hull_map_eq_of_mem_sides hg D.site]
  exact (G.map D.site).segment_subset_hull (left_mem_segment ..)

namespace Built

variable (B : Built h k D)
include B

theorem mem_faceSides_iff :
    G ∈ D.faceSides ↔ G ∈ D.boundary ∨ ∃ J ∈ D.hinges, G = J.before ∨ G = J.after := by
  simp only [faceSides, B.partition, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_coe,
    Hinge.sides, Multiset.mem_singleton]

theorem exists_reverse_faceSide (hg : G ∈ D.faceSides) (hb : G ∉ D.boundary) :
    ∃ A ∈ D.faceSides, A.edge = G.edge.swap := by
  obtain ⟨J, hj, hs⟩ := (B.mem_faceSides_iff.mp hg).resolve_left hb
  have he := (B.ok.2.1 J hj).1
  obtain ⟨h₁, h₂⟩ := B.hinge_mem_faceSides hj
  rcases hs with rfl | rfl
  · exact ⟨_, h₂, he⟩
  · exact ⟨_, h₁, by rw [he, Prod.swap_swap]⟩

theorem exists_next_outgoingSide (hu : u ∉ D.boundary.map Face.src) (hg : G ∈ D.outgoingSides u) :
    ∃ A ∈ D.outgoingSides u, A.dst = G.apex := by
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg.1
  have hr : G.rot.rot ∈ D.faceSides := by
    apply mem_faceSides_of_mem_sides (D.faces.get_mem i)
    rw [← Face.sides_eq_of_mem_sides hi]
    simp [Face.sides]
  have hb : G.rot.rot ∉ D.boundary := fun hm =>
    hu (B.closed.closed_vertices.mem_iff.mp (List.mem_map.mpr ⟨_, hm, hg.2⟩))
  obtain ⟨A, ha, he⟩ := B.exists_reverse_faceSide hr hb
  exact ⟨A, ⟨ha, (congrArg Prod.fst he).trans hg.2⟩, congrArg Prod.snd he⟩

theorem exists_mem_srcSector (hu : u ∉ D.boundary.map Face.src) (v : Point) :
    ∃ G ∈ D.outgoingSides u, v ∈ (G.map D.site).srcSector := by
  obtain ⟨G, hg, hs⟩ := B.exists_faceSide_src u
  refine exists_clockwise_sector (D.finite_outgoingSides u) ⟨G, hg, hs⟩
    (fun A => (D.site A.dst).point - (D.site A.src).point)
    (fun A => (D.site A.apex).point - (D.site A.src).point)
    (fun A ha => B.clockwise_of_mem_faceSides ha.1) ?_ v
  intro A ha
  obtain ⟨J, hj, he⟩ := B.exists_next_outgoingSide hu ha
  exact ⟨J, hj, by rw [he, hj.2, ha.2]⟩

theorem mem_interior_biUnion_incidentFaces (hu : u ∉ D.boundary.map Face.src) :
    (D.site u).point ∈ interior (⋃ i ∈ D.incidentFaces u, ((D.faces.get i).map D.site).hull) := by
  have near : ∀ᶠ x in 𝓝 (D.site u).point, ∀ G ∈ D.outgoingSides u,
      x ∈ (G.map D.site).hull ↔ x - (D.site u).point ∈ (G.map D.site).srcSector := by
    refine (D.finite_outgoingSides u).eventually_all.mpr fun G hg => ?_
    rw [← hg.2]
    exact (B.clockwise_of_mem_faceSides hg.1).eventually_mem_hull_iff_mem_srcSector
  rw [mem_interior_iff_mem_nhds, ← eventually_mem_set]
  filter_upwards [near] with x hx
  obtain ⟨G, hg, hv⟩ := B.exists_mem_srcSector hu (x - (D.site u).point)
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg.1
  refine mem_biUnion (show i ∈ D.incidentFaces u from ⟨G, hi, hg.2⟩) ?_
  rw [← Face.hull_map_eq_of_mem_sides hi D.site]
  exact (hx G hg).mpr hv

end Built

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem site_mem_interior_boundaryHull_iff :
    (D.site u).point ∈ interior (boundaryHull D.site D.boundary) ↔
      u ∉ D.boundary.map Face.src := by
  constructor
  · intro hi hu
    have hf := H.range_boundaryParam_subset_frontier
      (H.built.boundaryPoints_subset_range_boundaryParam ⟨u, hu, rfl⟩)
    exact hf.2 hi
  · intro hu
    exact interior_mono (iUnion₂_subset fun i _ => H.face_hull_subset_boundaryHull
      (D.faces.get_mem i)) (H.built.mem_interior_biUnion_incidentFaces hu)

theorem site_mem_frontier_boundaryHull_iff :
    (D.site u).point ∈ frontier (boundaryHull D.site D.boundary) ↔
      u ∈ D.boundary.map Face.src := by
  rw [mem_frontier_iff_notMem_interior (H.site_mem_boundaryHull u),
    H.site_mem_interior_boundaryHull_iff, not_not]

theorem eventually_incidentFaces (hu : u ∉ D.boundary.map Face.src) :
    ∀ᶠ x in 𝓝 (D.site u).point, ∀ i : Fin D.faces.length,
      x ∈ ((D.faces.get i).map D.site).hull → i ∈ D.incidentFaces u := by
  filter_upwards [isOpen_interior.mem_nhds (H.built.mem_interior_biUnion_incidentFaces hu)]
    with x hx i hi
  exact H.face_index_mem_of_mem_interior_biUnion hi hx

theorem site_mem_face_hull_iff_of_notMem_boundary (hu : u ∉ D.boundary.map Face.src)
    (i : Fin D.faces.length) :
    (D.site u).point ∈ ((D.faces.get i).map D.site).hull ↔ i ∈ D.incidentFaces u :=
  ⟨(H.eventually_incidentFaces hu).self_of_nhds i, site_mem_face_hull_of_incident⟩

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
