module

public import DelaunayDirect.LowerGP.PolygonCrossing
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.GDelta.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

theorem centroid_mem_interior_triangle {a b c : Point} (hor : orient a b c < 0) :
    (1 / 3 : ℝ) • (a + b + c) ∈ interior (convexHull ℝ {a, b, c}) := by
  rw [mem_interior_triangle_iff hor]
  simp only [orient, det₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hor ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hor]

namespace Face

theorem isCompact_hull (G : Face Site) : IsCompact G.hull :=
  (((finite_singleton G.apex.point).insert G.dst.point).insert G.src.point).isCompact_convexHull ℝ

theorem segment_subset_hull (G : Face Site) :
    segment ℝ G.src.point G.dst.point ⊆ G.hull :=
  segment_subset_convexHull (by simp) (by simp)

theorem hull_map_eq_of_mem_sides {ι : Type*} {G J : Face ι} (hg : G ∈ J.sides) (s : ι → Site) :
    (G.map s).hull = (J.map s).hull := by
  simp only [sides, Multiset.mem_add, Multiset.mem_singleton] at hg
  rcases hg with (rfl | rfl) | rfl <;> simp only [map_rot, hull_rot]

namespace Clockwise

variable {G : Face Site} (hG : G.Clockwise)
include hG

theorem interior_hull_nonempty : (interior G.hull).Nonempty :=
  ⟨_, centroid_mem_interior_triangle hG⟩

theorem closure_interior_hull : closure (interior G.hull) = G.hull :=
  ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    hG.interior_hull_nonempty).trans G.isCompact_hull.isClosed.closure_eq

theorem segment_subset_frontier_hull :
    segment ℝ G.src.point G.dst.point ⊆ frontier G.hull := by
  intro x hx
  exact (mem_frontier_iff_notMem_interior (G.segment_subset_hull hx)).mpr fun hi =>
    ((mem_interior_triangle_iff hG).mp hi).1.ne (orient_eq_zero_of_mem_segment hx)

end Clockwise

end Face

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S} {G : Face D.Vertex}
    {x : Point}

def offSides (D : RhombusSort S) : Set Point :=
  {x | ∀ G ∈ D.faceSides, x ∉ segment ℝ (D.site G.src).point (D.site G.dst).point}

theorem exists_face_index_of_mem_faceSides (hg : G ∈ D.faceSides) :
    ∃ i : Fin D.faces.length, G ∈ (D.faces.get i).sides := by
  obtain ⟨J, hj, hs⟩ := Multiset.mem_bind.mp hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Multiset.mem_coe.mp hj)
  exact ⟨i, hs⟩

namespace Built

variable (B : Built h k D)
include B

theorem mem_offSides_iff :
    x ∈ D.offSides ↔ ∀ i : Fin D.faces.length, x ∉ frontier ((D.faces.get i).map D.site).hull := by
  constructor
  · intro hoff i hf
    have hx := (Face.isCompact_hull _).isClosed.frontier_subset hf
    exact hf.2 ((B.mem_interior_face_iff hoff (D.faces.get_mem i)).mpr hx)
  · intro hf G hg hx
    obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
    apply hf i
    rw [← Face.hull_map_eq_of_mem_sides hi D.site]
    exact (B.clockwise_of_mem_faceSides hg).segment_subset_frontier_hull hx

theorem isOpen_dense_offSides : IsOpen D.offSides ∧ Dense D.offSides := by
  have he : D.offSides =
      (⋃ i : Fin D.faces.length, frontier ((D.faces.get i).map D.site).hull)ᶜ := by
    ext x
    simp only [B.mem_offSides_iff, mem_compl_iff, mem_iUnion, not_exists]
  rw [he, ← isClosed_isNowhereDense_iff_compl]
  refine ⟨isClosed_iUnion_of_finite fun _ => isClosed_frontier, IsNowhereDense.iUnion fun i => ?_⟩
  exact isClosed_frontier.isNowhereDense_iff.mpr (interior_frontier (Face.isCompact_hull _).isClosed)

theorem closure_inter_offSides {C : Set Point} (hc : closure (interior C) = C) :
    closure (C ∩ D.offSides) = C := by
  have hclosed : IsClosed C := by
    rw [← hc]
    exact isClosed_closure
  refine Subset.antisymm (closure_minimal inter_subset_left hclosed) ?_
  calc
    C = closure (interior C) := hc.symm
    _ ⊆ closure (C ∩ D.offSides) := closure_minimal
      ((B.isOpen_dense_offSides.2.open_subset_closure_inter isOpen_interior).trans
        (closure_mono (inter_subset_inter_left _ interior_subset))) isClosed_closure

end Built

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem closure_boundaryHull_inter_offSides :
    closure (boundaryHull D.site D.boundary ∩ D.offSides) =
      ⋃ i : Fin D.faces.length, ((D.faces.get i).map D.site).hull := by
  have heq : boundaryHull D.site D.boundary ∩ D.offSides =
      (⋃ i : Fin D.faces.length, ((D.faces.get i).map D.site).hull) ∩ D.offSides := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    exact and_congr_left fun hoff => H.mem_boundaryHull_iff_exists_face hoff
  rw [heq, iUnion_inter, closure_iUnion_of_finite]
  exact iUnion_congr fun i => H.built.closure_inter_offSides
    (H.built.ok.1 _ (D.faces.get_mem i)).1.closure_interior_hull

theorem face_hull_subset_boundaryHull (hg : G ∈ D.faces) :
    (G.map D.site).hull ⊆ boundaryHull D.site D.boundary := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
  have hs : closure (boundaryHull D.site D.boundary ∩ D.offSides) ⊆
      boundaryHull D.site D.boundary :=
    closure_minimal inter_subset_left (isCompact_boundaryHull ..).isClosed
  rw [H.closure_boundaryHull_inter_offSides] at hs
  exact (subset_iUnion _ i).trans hs

theorem faceSide_hull_subset_boundaryHull (hg : G ∈ D.faceSides) :
    (G.map D.site).hull ⊆ boundaryHull D.site D.boundary := by
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
  rw [Face.hull_map_eq_of_mem_sides hi D.site]
  exact H.face_hull_subset_boundaryHull (D.faces.get_mem i)

theorem site_mem_boundaryHull (i : D.Vertex) :
    (D.site i).point ∈ boundaryHull D.site D.boundary := by
  obtain ⟨G, hg, rfl⟩ := H.built.exists_faceSide_src i
  exact H.faceSide_hull_subset_boundaryHull hg
    ((G.map D.site).segment_subset_hull (left_mem_segment ..))

theorem interior_boundaryHull_nonempty : (interior (boundaryHull D.site D.boundary)).Nonempty := by
  obtain ⟨G, hg, _⟩ := H.built.exists_faceSide_src D.rightTerminalIdx
  exact (H.built.clockwise_of_mem_faceSides hg).interior_hull_nonempty.mono
    (interior_mono (H.faceSide_hull_subset_boundaryHull hg))

theorem closure_interior_boundaryHull :
    closure (interior (boundaryHull D.site D.boundary)) = boundaryHull D.site D.boundary :=
  ((convex_boundaryHull ..).closure_interior_eq_closure_of_nonempty_interior
    H.interior_boundaryHull_nonempty).trans (isCompact_boundaryHull ..).isClosed.closure_eq

theorem boundaryHull_eq_iUnion_face_hulls :
    boundaryHull D.site D.boundary = ⋃ i : Fin D.faces.length, ((D.faces.get i).map D.site).hull :=
  (H.built.closure_inter_offSides H.closure_interior_boundaryHull).symm.trans
    H.closure_boundaryHull_inter_offSides

theorem mem_boundaryHull_iff_exists_face_index :
    x ∈ boundaryHull D.site D.boundary ↔
      ∃ i : Fin D.faces.length, x ∈ ((D.faces.get i).map D.site).hull := by
  rw [H.boundaryHull_eq_iUnion_face_hulls, mem_iUnion]

theorem pairwise_disjoint_face_interiors :
    Pairwise fun i j : Fin D.faces.length =>
      Disjoint (interior ((D.faces.get i).map D.site).hull)
        (interior ((D.faces.get j).map D.site).hull) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  obtain ⟨y, hoff, hyi, hyj⟩ := H.built.isOpen_dense_offSides.2.exists_mem_open
    (isOpen_interior.inter isOpen_interior) ⟨x, hi, hj⟩
  have hy := H.face_hull_subset_boundaryHull (D.faces.get_mem i) (interior_subset hyi)
  exact hij (((H.existsUnique_face_interior_iff hoff).mpr hy).unique hyi hyj)

theorem disjoint_face_interior_hull {i j : Fin D.faces.length} (hij : i ≠ j) :
    Disjoint (interior ((D.faces.get i).map D.site).hull) ((D.faces.get j).map D.site).hull := by
  rw [← (H.built.ok.1 _ (D.faces.get_mem j)).1.closure_interior_hull]
  exact (H.pairwise_disjoint_face_interiors hij).closure_right isOpen_interior

theorem face_hull_injective :
    Function.Injective fun i : Fin D.faces.length => ((D.faces.get i).map D.site).hull := by
  intro i j he
  obtain ⟨x, hx⟩ := (H.built.ok.1 _ (D.faces.get_mem i)).1.interior_hull_nonempty
  apply H.pairwise_disjoint_face_interiors.eq
  exact fun hd => Set.disjoint_left.mp hd hx (interior_mono he.subset hx)

theorem existsUnique_face_index_of_mem_faceSides (hg : G ∈ D.faceSides) :
    ∃! i : Fin D.faces.length, G ∈ (D.faces.get i).sides := by
  obtain ⟨i, hi⟩ := exists_face_index_of_mem_faceSides hg
  refine ⟨i, hi, fun j hj => H.face_hull_injective ?_⟩
  exact (Face.hull_map_eq_of_mem_sides hj D.site).symm.trans
    (Face.hull_map_eq_of_mem_sides hi D.site)

theorem face_interior_subset_offSides (i : Fin D.faces.length) :
    interior ((D.faces.get i).map D.site).hull ⊆ D.offSides := by
  intro x hx
  refine H.built.mem_offSides_iff.mpr fun j hj => ?_
  rcases eq_or_ne i j with rfl | hne
  · exact hj.2 hx
  · exact Set.disjoint_left.mp (H.disjoint_face_interior_hull hne) hx
      ((Face.isCompact_hull _).isClosed.frontier_subset hj)

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
