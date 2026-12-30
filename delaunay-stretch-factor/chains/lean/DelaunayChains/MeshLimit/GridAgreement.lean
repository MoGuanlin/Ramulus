module

public import DelaunayChains.MeshLimit.GridTriangles
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set Filter
open scoped Topology

namespace OrientedSquare

variable (B : OrientedSquare) (n : ℕ)

theorem exists_gridHull (p : Pt) :
    ∃ z, p ∈ convexHull ℝ (B.gridVertices n z : Set Pt) := by
  let F := ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toAffineEquiv.trans B.placement.toAffineEquiv
  obtain ⟨⟨a, b⟩, rfl⟩ := F.surjective p
  let ends (k : ℤ) := (fun j : ℤ => (j : ℝ) * meshStep n) '' ({k, k + 1} : Set ℤ)
  have side (t : ℝ) : t ∈ convexHull ℝ (ends ⌊t / meshStep n⌋) := by
    have hl := (le_div_iff₀ (meshStep_pos n)).mp (Int.floor_le (t / meshStep n))
    have hu := (div_lt_iff₀ (meshStep_pos n)).mp (Int.lt_floor_add_one (t / meshStep n))
    dsimp only [ends]
    rw [image_pair, Int.cast_add, Int.cast_one, convexHull_pair,
      segment_eq_Icc (hl.trans hu.le)]
    exact ⟨hl, hu.le⟩
  let z := (⌊a / meshStep n⌋, ⌊b / meshStep n⌋)
  have h : (a, b) ∈ convexHull ℝ (ends z.1 ×ˢ ends z.2) := by
    rw [convexHull_prod]
    exact ⟨side a, side b⟩
  have hm := mem_image_of_mem F.toAffineMap h
  rw [AffineMap.image_convexHull] at hm
  refine ⟨z, convexHull_mono ?_ hm⟩
  rintro _ ⟨⟨s, t⟩, ⟨⟨j, hj, rfl⟩, ⟨k, hk, rfl⟩⟩, rfl⟩
  refine Finset.mem_image.mpr ⟨(j, k), ?_, rfl⟩
  simpa [cornerIndices] using And.intro hj hk

theorem dist_le_two_meshStep (z : ℤ × ℤ) {p q : Pt}
    (hp : p ∈ (B.gridDisk n z).closedDisk) (hq : q ∈ (B.gridDisk n z).closedDisk) :
    dist p q ≤ 2 * meshStep n := by
  have hr : (B.gridDisk n z).radius ≤ meshStep n :=
    Real.sqrt_le_iff.mpr ⟨(meshStep_pos n).le, half_le_self (sq_nonneg _)⟩
  rw [two_mul]
  exact (dist_triangle_right p q (B.gridDisk n z).center).trans
    (add_le_add ((Metric.mem_closedBall.mp hp).trans hr) ((Metric.mem_closedBall.mp hq).trans hr))

end OrientedSquare

namespace MeshData

variable (D : MeshData) {i : ℕ} {A : Set Pt}

structure GridInPatch (i n : ℕ) (U : Set Pt) : Prop where
  included : i ≤ n
  disks : ∀ z, (U ∩ convexHull ℝ ((D.square i).gridVertices n z : Set Pt)).Nonempty →
    ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i

theorem eventually_gridInPatch (hA : IsCompact A) (ha : A ⊆ D.patch i) :
    ∃ ε > 0, Metric.thickening ε A ⊆ D.patch i ∧
      ∀ᶠ n in atTop, D.GridInPatch i n (Metric.thickening ε A) := by
  obtain ⟨δ, hδ, hsub⟩ := hA.exists_thickening_subset_open (D.open_patch i) ha
  refine ⟨δ / 2, half_pos hδ, (Metric.thickening_mono (half_le_self hδ.le) A).trans hsub, ?_⟩
  have hs : Tendsto (fun n => 2 * meshStep n) atTop (𝓝 0) := by
    simpa using tendsto_meshStep.const_mul 2
  filter_upwards [eventually_ge_atTop i, hs.eventually_lt_const (half_pos hδ)] with n hi hn
  refine ⟨hi, ?_⟩
  rintro z ⟨p, hp, hg⟩ q hq
  obtain ⟨x, hx, hpx⟩ := Metric.mem_thickening_iff.mp hp
  have hqp := (D.square i).dist_le_two_meshStep n z hq ((D.square i).gridHull_subset_disk n z hg)
  exact hsub (Metric.mem_thickening_iff.mpr ⟨x, hx, (dist_triangle q p x).trans_lt
    ((add_lt_add (hqp.trans_lt hn) hpx).trans_eq (add_halves δ))⟩)

end MeshData

theorem triangle_eq_of_notMem_pairLines {S : Finset Pt} (A : DelaunayTriangulation S)
    {T R : Triangle} (hT : T ∈ A.triangles) (hR : R ∈ A.triangles)
    {p : Pt} (ht : p ∈ T.region) (hr : p ∈ R.region) (hoff : p ∉ pairLines T.vertices) :
    T = R := by
  classical
  have hm : p ∈ convexHull ℝ ((T.vertices ∩ R.vertices : Finset Pt) : Set Pt) := by
    rw [Finset.coe_inter, ← A.common_face T hT R hR]
    exact ⟨ht, hr⟩
  have hc := three_le_card_of_notMem_pairLines T.noncollinear Finset.inter_subset_left hm hoff
  exact triangle_eq_of_vertices_eq
    ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (T.card_vertices.trans_le hc)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (R.card_vertices.trans_le hc)))

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D)

structure GridAgreement (i n : ℕ) (U : Set Pt) : Prop where
  triangles : ∀ T : Triangle, (U ∩ T.region).Nonempty →
    (T ∈ (M.triangulation C n).triangles ↔
      ∃ z, (D.square i).IsGridTriangle n z (T.vertices : Set Pt))
  edges : ∀ ⦃u v : M.sites n⦄, (M.triangulation C n).graph.Adj u v →
    (U ∩ segment ℝ u.val v.val).Nonempty →
    segment ℝ u.val v.val ⊆ D.patch i ∧ ∃ w ∈ (D.square i).gridDirections,
      v.val - u.val = meshStep n • w ∨ u.val - v.val = meshStep n • w

theorem gridAgreement {i n : ℕ} {U : Set Pt} (hU : IsOpen U) (h : D.GridInPatch i n U) :
    M.GridAgreement C i n U := by
  constructor
  · rintro T ⟨p, hp, ht⟩
    constructor
    · intro hT
      have hcl : p ∈ closure (T.region \ pairLines T.vertices) :=
        (closure_hull_sdiff_pairLines T.noncollinear).symm.subset ht
      obtain ⟨q, hq, hqt, hoff⟩ := mem_closure_iff.mp hcl U hU hp
      obtain ⟨z, hg⟩ := (D.square i).exists_gridHull n q
      have hd := h.disks z ⟨q, hq, hg⟩
      have hO := M.gridDisk_retained h.included hd
      rw [← M.gridDisk_boundarySites h.included hd] at hg
      obtain ⟨R, hr, hqr⟩ := (triangulateCell hO (D.prescribed_noncrossing n C)).cover q hg
      obtain ⟨hR, hc⟩ := (M.mem_triangulateCell_iff C hO).mp hr
      obtain rfl := triangle_eq_of_notMem_pairLines _ hT hR hqt hqr hoff
      exact ⟨z, (M.grid_triangles_iff C h.included hd _).mp ⟨_, hT, hc, rfl⟩⟩
    · rintro ⟨z, hz⟩
      have hd := h.disks z ⟨p, hp, convexHull_mono hz.subset_gridVertices ht⟩
      obtain ⟨R, hR, _, he⟩ := (M.grid_triangles_iff C h.included hd _).mpr hz
      rwa [← triangle_eq_of_vertices_eq (Finset.coe_injective he)]
  · rintro u v he ⟨p, hp, hs⟩
    obtain ⟨q, hq, ho⟩ := mem_closure_iff.mp (segment_subset_closure_openSegment hs) U hU hp
    obtain ⟨z, hg⟩ := (D.square i).exists_gridHull n q
    have hd := h.disks z ⟨q, hq, hg⟩
    obtain ⟨hu, hv⟩ := M.adj_gridVertices C h.included hd he ho hg
    exact ⟨(segment_subset_convexHull hu hv).trans
      (((D.square i).gridHull_subset_disk n z).trans hd), M.adj_gridDirection C h.included hd he ho hg⟩

theorem eventually_gridAgreement {i : ℕ} {A : Set Pt} (hA : IsCompact A) (ha : A ⊆ D.patch i) :
    ∃ ε > 0, Metric.thickening ε A ⊆ D.patch i ∧
      ∀ᶠ n in atTop, M.GridAgreement C i n (Metric.thickening ε A) := by
  obtain ⟨ε, hε, hs, he⟩ := D.eventually_gridInPatch hA ha
  exact ⟨ε, hε, hs, he.mono fun _ hn => M.gridAgreement C Metric.isOpen_thickening hn⟩

end FiniteMesh

end DelaunayChains.MeshLimit
