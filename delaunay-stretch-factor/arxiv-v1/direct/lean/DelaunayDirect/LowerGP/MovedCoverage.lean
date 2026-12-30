module

public import DelaunayDirect.LowerGP.MovedFaces
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Affine

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology

variable {α : Type*} {l : Filter α} {y : α → Point} {z : Point}

namespace Face.TendstoPoints

variable {g : α → Face Site} {G : Face Site} (hg : TendstoPoints g l G) (hc : G.Clockwise)
include hg hc

theorem eventually_mem_interior_hull (hy : Tendsto y l (𝓝 z)) (hz : z ∈ interior G.hull) :
    ∀ᶠ t in l, y t ∈ interior (g t).hull := by
  obtain ⟨ha, hb, hd⟩ := (mem_interior_triangle_iff hc).mp hz
  filter_upwards [hg.eventually_clockwise hc,
    (tendsto_orient hg.src hg.dst hy).eventually_lt_const ha,
    (tendsto_orient hg.dst hg.apex hy).eventually_lt_const hb,
    (tendsto_orient hg.apex hg.src hy).eventually_lt_const hd] with t ht ha' hb' hd'
  exact (mem_interior_triangle_iff ht).mpr ⟨ha', hb', hd'⟩

theorem eventually_mem_hull_iff_of_openSegment (hy : Tendsto y l (𝓝 z))
    (hz : z ∈ openSegment ℝ G.src.point G.dst.point) :
    ∀ᶠ t in l, y t ∈ (g t).hull ↔ orient (g t).src.point (g t).dst.point (y t) ≤ 0 := by
  obtain ⟨ha, hb⟩ := hc.other_sides_neg hz
  filter_upwards [hg.eventually_clockwise hc,
    (tendsto_orient hg.dst hg.apex hy).eventually_lt_const ha,
    (tendsto_orient hg.apex hg.src hy).eventually_lt_const hb] with t ht ha' hb'
  exact (mem_triangle_iff ht).trans (and_iff_left ⟨ha'.le, hb'.le⟩)

theorem eventually_mem_hull_iff_mem_srcSector (hy : Tendsto y l (𝓝 G.src.point)) :
    ∀ᶠ t in l, y t ∈ (g t).hull ↔ y t - (g t).src.point ∈ (g t).srcSector := by
  filter_upwards [hg.eventually_clockwise hc,
    (tendsto_orient hg.dst hg.apex hy).eventually_lt_const hc.rot] with t ht ho
  rw [hull, mem_triangle_iff ht, and_iff_right ho.le,
    orient_swap_left (g t).src.point (g t).apex.point, neg_nonpos]
  rfl

end Face.TendstoPoints

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S} {u v : D.Vertex}
    {G : Face D.Vertex} {p : α → D.Vertex → Point}

theorem tendstoPoints_withPoints (G : Face D.Vertex)
    (hp : ∀ u, Tendsto (fun t => p t u) l (𝓝 (D.site u).point)) :
    Face.TendstoPoints (fun t => G.map (D.withPoints (p t))) l (G.map D.site) :=
  G.tendstoPoints_map (p := fun t => D.withPoints (p t)) hp

namespace Built

variable (B : Built h k D) (hp : ∀ u, Tendsto (fun t => p t u) l (𝓝 (D.site u).point))
include B hp

theorem eventually_mem_movedRegion_of_openSegment (hg : G ∈ D.faceSides) (hb : G ∉ D.boundary)
    (hy : Tendsto y l (𝓝 z))
    (hz : z ∈ openSegment ℝ (D.site G.src).point (D.site G.dst).point) :
    ∀ᶠ t in l, y t ∈ D.movedRegion (p t) := by
  obtain ⟨A, ha, he⟩ := B.exists_reverse_faceSide hg hb
  have hs : A.src = G.dst := congrArg Prod.fst he
  have hd : A.dst = G.src := congrArg Prod.snd he
  have hz' : z ∈ openSegment ℝ (D.site A.src).point (D.site A.dst).point := by
    rwa [hs, hd, openSegment_symm]
  filter_upwards [(tendstoPoints_withPoints G hp).eventually_mem_hull_iff_of_openSegment
    (B.clockwise_of_mem_faceSides hg) hy hz,
    (tendstoPoints_withPoints A hp).eventually_mem_hull_iff_of_openSegment
      (B.clockwise_of_mem_faceSides ha) hy hz'] with t ht ht'
  rcases le_total (orient (p t G.src) (p t G.dst) (y t)) 0 with hl | hr
  · exact movedFaceSide_hull_subset_movedRegion _ hg (ht.mpr hl)
  apply movedFaceSide_hull_subset_movedRegion _ ha
  apply ht'.mpr
  change orient (p t A.src) (p t A.dst) (y t) ≤ 0
  rwa [hs, hd, orient_swap_left, neg_nonpos]

theorem eventually_mem_movedRegion_of_vertex (hu : u ∉ D.boundary.map Face.src)
    (hy : Tendsto y l (𝓝 (D.site u).point)) :
    ∀ᶠ t in l, y t ∈ D.movedRegion (p t) := by
  have near : ∀ᶠ t in l, ∀ G ∈ D.outgoingSides u,
      (G.map (D.withPoints (p t))).Clockwise ∧
      (y t ∈ (G.map (D.withPoints (p t))).hull ↔
        y t - p t u ∈ (G.map (D.withPoints (p t))).srcSector) := by
    refine (D.finite_outgoingSides u).eventually_all.mpr fun G hg => ?_
    have ht := tendstoPoints_withPoints G hp
    have hc := B.clockwise_of_mem_faceSides hg.1
    rw [← hg.2] at hy ⊢
    exact (ht.eventually_clockwise hc).and (ht.eventually_mem_hull_iff_mem_srcSector hc hy)
  obtain ⟨A, ha, hs⟩ := B.exists_faceSide_src u
  filter_upwards [near] with t ht
  obtain ⟨G, hg, hv⟩ := exists_clockwise_sector (D.finite_outgoingSides u) ⟨A, ha, hs⟩
    (fun J => p t J.dst - p t J.src) (fun J => p t J.apex - p t J.src)
    (fun J hj => (ht J hj).1) (fun J hj => by
      obtain ⟨L, hl, he⟩ := B.exists_next_outgoingSide hu hj
      exact ⟨L, hl, by rw [he, hl.2, hj.2]⟩) (y t - p t u)
  exact movedFaceSide_hull_subset_movedRegion _ hg.1 ((ht G hg).2.mpr hv)

end Built

def CommonRun (D : RhombusSort S) (h : ℝ) (w : List ℝ) (u v : D.Vertex) : Prop :=
  ∃ (φ : ℝ) (T : DirectionRun w φ)
    (A : RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T),
    u ∈ A.vertices ∧ v ∈ A.vertices

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem eventually_mem_movedRegion (hp : ∀ u, Tendsto (fun t => p t u) l (𝓝 (D.site u).point))
    (hy : Tendsto y l (𝓝 z)) (hz : z ∈ interior (boundaryHull D.site D.boundary)) :
    ∀ᶠ t in l, y t ∈ D.movedRegion (p t) := by
  obtain ⟨i, hi⟩ := H.mem_boundaryHull_iff_exists_face_index.mp (interior_subset hz)
  by_cases hm : z ∈ interior ((D.faces.get i).map D.site).hull
  · have hc := (H.built.ok.1 _ (D.faces.get_mem i)).1
    filter_upwards [(tendstoPoints_withPoints _ hp).eventually_mem_interior_hull hc hy hm]
      with t ht
    exact mem_movedRegion_iff.mpr ⟨i, interior_subset ht⟩
  obtain ⟨G, hg, hs⟩ := (H.built.mem_frontier_face_hull_iff i).mp
    ((mem_frontier_iff_notMem_interior hi).mpr hm)
  have hb : G ∉ D.boundary := fun h => (H.boundary_segment_subset_frontier h hs).2 hz
  rw [← insert_endpoints_openSegment] at hs
  rcases hs with rfl | rfl | hs
  · exact H.built.eventually_mem_movedRegion_of_vertex hp
      (H.site_mem_interior_boundaryHull_iff.mp hz) hy
  · exact H.built.eventually_mem_movedRegion_of_vertex hp
      (H.site_mem_interior_boundaryHull_iff.mp hz) hy
  exact H.built.eventually_mem_movedRegion_of_openSegment hp
    (mem_faceSides_of_mem_sides (D.faces.get_mem i) hg) hb hy hs

theorem exists_closedBall_subset_movedRegion (hz : z ∈ interior (boundaryHull D.site D.boundary)) :
    ∃ r > 0, Metric.closedBall z r ⊆ interior (boundaryHull D.site D.boundary) ∧
      ∀ᶠ x in 𝓝 (fun u => (D.site u).point), Metric.closedBall z r ⊆ interior (D.movedRegion x) := by
  let a := fun u => (D.site u).point
  have hcov : {q : (D.Vertex → Point) × Point | q.2 ∈ D.movedRegion q.1} ∈ 𝓝 (a, z) :=
    H.eventually_mem_movedRegion (p := Prod.fst) (y := Prod.snd)
      (fun u => ((continuous_apply u).comp continuous_fst).tendsto (a, z))
      (continuous_snd.tendsto (a, z)) hz
  obtain ⟨U, W, ho, ha, hw, hzw, hsub⟩ := mem_nhds_prod_iff'.mp hcov
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_interior.mem_nhds hz) (hw.mem_nhds hzw))
  refine ⟨r, hr, hball.trans inter_subset_left, ?_⟩
  filter_upwards [ho.mem_nhds ha] with x hx
  exact (hball.trans inter_subset_right).trans
    (interior_maximal (fun y hy => hsub (a := (x, y)) ⟨hx, hy⟩) hw)

theorem site_mem_run_segment_iff {φ : ℝ} {T : DirectionRun w φ}
    (A : RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T) (u : D.Vertex) :
    (D.site u).point ∈ segment ℝ (D.site A.start).point (D.site A.stop).point ↔
      u ∈ A.vertices := by
  refine ⟨fun hu => ?_, A.mem_segment⟩
  have hb := H.site_mem_frontier_boundaryHull_iff.mp (A.segment_subset_frontier hu)
  exact (A.mem_segment_iff hb).mp hu

theorem mem_frontier_iff_commonRun
    (hz : z ∈ openSegment ℝ (D.site u).point (D.site v).point) :
    z ∈ frontier (boundaryHull D.site D.boundary) ↔ D.CommonRun h w u v := by
  refine (H.mem_frontier_iff_segment_subset_run
    (p := H.vertexEquiv u) (q := H.vertexEquiv v) hz).trans ?_
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun A => ?_
  exact ⟨fun hs => ⟨(H.site_mem_run_segment_iff A u).mp (hs (left_mem_segment ..)),
    (H.site_mem_run_segment_iff A v).mp (hs (right_mem_segment ..))⟩,
    fun ⟨hu, hv⟩ => (convex_segment ..).segment_subset (A.mem_segment hu) (A.mem_segment hv)⟩

theorem midpoint_mem_interior_iff_not_commonRun (u v : D.Vertex) :
    midpoint ℝ (D.site u).point (D.site v).point ∈ interior (boundaryHull D.site D.boundary) ↔
      ¬ D.CommonRun h w u v := by
  have hm := (convex_boundaryHull ..).segment_subset (H.site_mem_boundaryHull u)
    (H.site_mem_boundaryHull v) (midpoint_mem_segment ..)
  rw [← H.mem_frontier_iff_commonRun (u := u) (v := v) (midpoint_mem_openSegment ..),
    mem_frontier_iff_notMem_interior hm, not_not]

theorem eventually_midpoint_mem_movedRegion :
    ∀ᶠ x in 𝓝 (fun u => (D.site u).point), ∀ u v, ¬ D.CommonRun h w u v →
      midpoint ℝ (x u) (x v) ∈ interior (D.movedRegion x) := by
  refine eventually_all.mpr fun u => eventually_all.mpr fun v =>
    eventually_imp_distrib_left.mpr fun hn => ?_
  obtain ⟨r, hr, _, hc⟩ := H.exists_closedBall_subset_movedRegion
    ((H.midpoint_mem_interior_iff_not_commonRun u v).mpr hn)
  have hm := ((continuous_apply u).tendsto (fun i => (D.site i).point)).midpoint (R := ℝ)
    ((continuous_apply v).tendsto _)
  filter_upwards [hc, hm.eventually_mem (Metric.closedBall_mem_nhds _ hr)] with x hx hy
  exact hx hy

theorem eventually_legal_adj_oldEdge_or_commonRun :
    ∀ᶠ x in 𝓝 (fun u => (D.site u).point), ∀ (C : D.StrictCircles x)
      (L : LegalDelaunay (D.movedSites x)) (u v : D.Vertex),
      L.graph.Adj (C.vertexEquiv H.built u) (C.vertexEquiv H.built v) →
        D.OldEdge u v ∨ D.CommonRun h w u v := by
  filter_upwards [H.eventually_midpoint_mem_movedRegion] with x hx C L u v huv
  by_cases hn : D.CommonRun h w u v
  · exact .inr hn
  exact .inl ((C.midpoint_mem_movedRegion_iff H.built huv).mp (interior_subset (hx u v hn)))

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
