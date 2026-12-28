module

public import DelaunayDirect.LowerGP.FaceIntersections
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort.Sorted

open Set

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S} {h : ℝ}
    {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)
    {p q : D.sitePoints} {i : Fin D.faces.length}

private theorem sbtw_of_mem_openSegment {a b x : Point} (hne : a ≠ b)
    (hx : x ∈ openSegment ℝ a b) : Sbtw ℝ a x b := by
  rw [sbtw_iff_mem_image_Ioo_and_ne, ← openSegment_eq_image_lineMap]
  exact ⟨hx, hne⟩

include H

theorem four_le_card_sitePoints : 4 ≤ D.sitePoints.card := by
  rw [H.card_sitePoints, H.built.counts.1]
  exact H.built.four_le_boundary_length.trans (Nat.le_add_right ..)

theorem coe_mem_boundaryHull (p : D.sitePoints) : (p : Point) ∈ boundaryHull D.site D.boundary := by
  rw [← H.convexHull_sitePoints]
  exact subset_convexHull ℝ _ p.property

theorem sideGraph_adj_of_mem_face_hull (hne : p ≠ q)
    (hp : (p : Point) ∈ ((D.faces.get i).map D.site).hull)
    (hq : (q : Point) ∈ ((D.faces.get i).map D.site).hull) : H.sideGraph.Adj p q := by
  obtain ⟨u, rfl⟩ := H.vertexEquiv.surjective p
  obtain ⟨v, rfl⟩ := H.vertexEquiv.surjective q
  have hu := (H.site_mem_face_hull_iff u i).mp hp
  have hv := (H.site_mem_face_hull_iff v i).mp hq
  obtain ⟨G, hg, heq⟩ := exists_side_of_mem_faceVertices hu hv
    (H.vertexEquiv.injective.ne_iff.mp hne)
  exact H.sideGraph_adj_iff.mpr ⟨G, mem_faceSides_of_mem_sides (D.faces.get_mem i) hg,
    congrArg (Sym2.map H.vertexEquiv) heq⟩

theorem exists_hinge_of_preconnected {t : Set Point} (ht : IsPreconnected t)
    (hsub : t ⊆ boundaryHull D.site D.boundary) (hoff : ∀ u, (D.site u).point ∉ t)
    (hin : (t ∩ ((D.faces.get i).map D.site).hull).Nonempty)
    (hout : ¬ t ⊆ ((D.faces.get i).map D.site).hull) :
    ∃ j, i ≠ j ∧ ∃ J ∈ D.hinges, D.HingeBetween i j J ∧
      (t ∩ openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point).Nonempty := by
  let other := ⋃ j : {j : Fin D.faces.length // i ≠ j}, ((D.faces.get j.val).map D.site).hull
  have hc : IsClosed other := isClosed_iUnion_of_finite fun _ => (Face.isCompact_hull _).isClosed
  have cover : t ⊆ ((D.faces.get i).map D.site).hull ∪ other := by
    intro x hx
    obtain ⟨j, hj⟩ := H.mem_boundaryHull_iff_exists_face_index.mp (hsub hx)
    rcases eq_or_ne i j with rfl | hij
    · exact .inl hj
    · exact .inr (mem_iUnion.mpr ⟨⟨j, hij⟩, hj⟩)
  obtain ⟨y, hy, hny⟩ := Set.not_subset.mp hout
  obtain ⟨x, hx, hi, ho⟩ := isPreconnected_closed_iff.mp ht _ _
    (Face.isCompact_hull _).isClosed hc cover hin ⟨y, hy, (cover hy).resolve_left hny⟩
  obtain ⟨⟨j, hij⟩, hj⟩ := mem_iUnion.mp ho
  rcases (H.mem_face_hull_inter_iff hij).mp ⟨hi, hj⟩ with ⟨u, _, rfl⟩ | ⟨J, hJ, hpair, hx'⟩
  · exact (hoff u hx).elim
  · exact ⟨j, hij, J, hJ, hpair, x, hx, hx'⟩

theorem exists_hinge_of_not_adj (hc : Consecutive p q) (hn : ¬ H.sideGraph.Adj p q) :
    ∃ J ∈ D.hinges, ∃ x : Point, Sbtw ℝ (p : Point) x (q : Point) ∧
      Sbtw ℝ (D.site J.before.src).point x (D.site J.before.dst).point := by
  have hne := Subtype.val_injective.ne hc.1
  have hsub := (convex_boundaryHull ..).openSegment_subset
    (H.coe_mem_boundaryHull p) (H.coe_mem_boundaryHull q)
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (p : Point) (q : Point)
  obtain ⟨i, hi⟩ := H.mem_boundaryHull_iff_exists_face_index.mp (hsub hm)
  have hoff (u : D.Vertex) : (D.site u).point ∉ openSegment ℝ (p : Point) (q : Point) :=
    fun hx => hc.2 (H.vertexEquiv u) (sbtw_of_mem_openSegment hne hx)
  have hout : ¬ openSegment ℝ (p : Point) (q : Point) ⊆ ((D.faces.get i).map D.site).hull := by
    intro hs
    have hcl := closure_minimal hs (Face.isCompact_hull _).isClosed
    rw [closure_openSegment] at hcl
    exact hn (H.sideGraph_adj_of_mem_face_hull hc.1 (hcl (left_mem_segment ..))
      (hcl (right_mem_segment ..)))
  obtain ⟨_, _, J, hJ, _, x, hx, hj⟩ := H.exists_hinge_of_preconnected
    (convex_openSegment ..).isPreconnected hsub hoff ⟨_, hm, hi⟩ hout
  have hcw := H.built.clockwise_of_mem_faceSides (H.built.hinge_mem_faceSides hJ).1
  exact ⟨J, hJ, x, sbtw_of_mem_openSegment hne hx,
    sbtw_of_mem_openSegment hcw.src_point_ne_dst_point hj⟩

theorem sideGraph_maximal : ∀ ⦃p q : D.sitePoints⦄,
    Consecutive p q → Compatible H.sideGraph p q → H.sideGraph.Adj p q := by
  intro p q hc hcomp
  by_contra hn
  obtain ⟨J, hJ, _, hx, hj⟩ := H.exists_hinge_of_not_adj hc hn
  have hg := (H.built.hinge_mem_faceSides hJ).1
  exact hn (H.sideGraph_adj_iff.mpr ⟨J.before, hg,
    hcomp (H.sideGraph_adj_of_mem_faceSides hg) hx hj⟩)

theorem mem_frontier_iff_segment_subset_run {x : Point}
    (hx : x ∈ openSegment ℝ (p : Point) (q : Point)) :
    x ∈ frontier (boundaryHull D.site D.boundary) ↔
      ∃ (φ : ℝ) (T : DirectionRun w φ)
        (A : RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T),
        segment ℝ (p : Point) (q : Point) ⊆
          segment ℝ (D.site A.start).point (D.site A.stop).point := by
  rw [H.frontier_eq_iUnion_runs]
  simp only [mem_iUnion]
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun A => ?_
  have hp := H.coe_mem_boundaryHull p
  have hq := H.coe_mem_boundaryHull q
  exact ⟨fun ha => (convex_segment ..).segment_subset
    (A.isExtreme_segment.left_mem_of_mem_openSegment hp hq ha hx)
    (A.isExtreme_segment.right_mem_of_mem_openSegment hp hq ha hx),
    fun hs => hs (openSegment_subset_segment ℝ _ _ hx)⟩

end DelaunayDirect.LowerGP.RhombusSort.Sorted
