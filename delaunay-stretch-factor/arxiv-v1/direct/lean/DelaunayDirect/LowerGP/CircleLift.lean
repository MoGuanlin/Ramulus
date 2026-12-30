module

public import DelaunayDirect.LowerGP.CircleTriangulation
import Mathlib.Topology.LocallyFinite

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set Filter Topology
open AffineMap (lineMap)

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S}
    {i j k : Fin D.faces.length} {x : D.Vertex → Point} {u : D.Vertex}
    {G A : Face D.Vertex} {J : Hinge D.Vertex} {y z : Point}

open scoped Classical in
def circleLift (D : RhombusSort S) (i : Fin D.faces.length) (x : D.Vertex → Point)
    (y : Point) : ℝ :=
  if hy : ∃ j ∈ D.equalityFaces i, y ∈ (D.movedFace x j).hull then
    (D.movedFace x hy.choose).heightPlane y
  else 0

namespace StrictPlacement

variable (Q : D.StrictPlacement (D.withPoints x))
include Q

theorem movedFace_heightPlane_lt_iff (hg : G ∈ (D.faces.get j).sides)
    (ha : A ∈ (D.faces.get k).sides) (hp : D.PairedSides G A) :
    (D.movedFace x j).heightPlane y < (D.movedFace x k).heightPlane y ↔
      0 < orient (x G.src) (x G.dst) y := by
  have cg := Q.clockwise_side _ (mem_faceSides_of_mem_sides (D.faces.get_mem j) hg)
  have ca := Q.clockwise_side _ (mem_faceSides_of_mem_sides (D.faces.get_mem k) ha)
  have hs := hp.strict Q
  have hr : (A.map (D.withPoints x)).edge = (G.map (D.withPoints x)).edge.swap :=
    congrArg (Prod.map (D.withPoints x) (D.withPoints x)) hs.1
  rw [← Face.heightPlane_map_eq_of_mem_sides hg (Q.clockwise (D.faces.get_mem j)),
    ← Face.heightPlane_map_eq_of_mem_sides ha (Q.clockwise (D.faces.get_mem k)),
    ← sub_pos, Face.heightPlane_sub_of_reverse hr,
    mul_pos_iff_of_pos_right ((cg.cot_add_cot_pos_iff ca).mpr hs.2)]
  rfl

theorem movedFace_heightPlane_le_of_hinge (hJ : J ∈ D.hinges) (hjk : D.HingeBetween j k J)
    (hy : y ∈ (D.movedFace x j).hull) :
    (D.movedFace x k).heightPlane y ≤ (D.movedFace x j).heightPlane y := by
  obtain ⟨G, hg, A, ha, hp⟩ : ∃ G ∈ (D.faces.get j).sides, ∃ A ∈ (D.faces.get k).sides,
      D.PairedSides G A := by
    rcases hjk with ⟨hb, ha⟩ | ⟨hb, ha⟩
    · exact ⟨_, hb, _, ha, .inl hJ⟩
    · exact ⟨_, ha, _, hb, .inr hJ⟩
  rw [← Face.hull_map_eq_of_mem_sides hg (D.withPoints x)] at hy
  have cg := Q.clockwise_side _ (mem_faceSides_of_mem_sides (D.faces.get_mem j) hg)
  exact le_of_not_gt fun ht =>
    (triangle_support cg hy).1.not_gt ((Q.movedFace_heightPlane_lt_iff hg ha hp).mp ht)

end StrictPlacement

namespace Sorted

variable {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w) (P : D.CircleOrder i x)

include H P

theorem movedFace_heightPlane_vertex (hj : j ∈ D.equalityFaces i) (hu : u ∈ D.faceVertices j) :
    (D.movedFace x j).heightPlane (x u) = ‖x u‖ ^ 2 := by
  obtain ⟨G, hg, rfl⟩ := hu
  rw [← Face.heightPlane_map_eq_of_mem_sides hg (H.movedFace_clockwise P hj)]
  exact (G.map (D.withPoints x)).heightPlane_src

theorem heightPlane_eqOn_movedFace_hull_inter (hj : j ∈ D.equalityFaces i)
    (hk : k ∈ D.equalityFaces i) :
    EqOn (D.movedFace x j).heightPlane (D.movedFace x k).heightPlane
      ((D.movedFace x j).hull ∩ (D.movedFace x k).hull) := by
  rw [H.movedFace_hull_inter P hj hk]
  have he : EqOn (D.movedFace x j).heightPlane.toAffineMap (D.movedFace x k).heightPlane.toAffineMap
      (x '' (D.faceVertices j ∩ D.faceVertices k)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (H.movedFace_heightPlane_vertex P hj hu.1).trans
      (H.movedFace_heightPlane_vertex P hk hu.2).symm
  exact (AffineMap.eqOn_affineSpan he).mono (convexHull_subset_affineSpan _)

theorem circleLift_eqOn_movedFace (hj : j ∈ D.equalityFaces i) :
    EqOn (D.circleLift i x) (D.movedFace x j).heightPlane (D.movedFace x j).hull := by
  intro y hy
  have hm : ∃ k ∈ D.equalityFaces i, y ∈ (D.movedFace x k).hull := ⟨j, hj, hy⟩
  rw [circleLift, dite_eq_left hm]
  exact H.heightPlane_eqOn_movedFace_hull_inter P hm.choose_spec.1 hj ⟨hm.choose_spec.2, hy⟩

theorem circleLift_vertex (hu : u ∈ D.circleVertices i) :
    D.circleLift i x (x u) = ‖x u‖ ^ 2 := by
  have hm : x u ∈ D.circleHull i x := subset_convexHull ℝ _ (mem_image_of_mem x hu)
  obtain ⟨j, hj, hy⟩ := (H.mem_circleHull_iff_exists_movedFace P).mp hm
  exact (H.circleLift_eqOn_movedFace P hj hy).trans
    (H.movedFace_heightPlane_vertex P hj ((H.vertex_mem_movedFace_hull_iff P hj hu).mp hy))

theorem continuousOn_circleLift : ContinuousOn (D.circleLift i x) (D.circleHull i x) := by
  rw [H.circleHull_eq_biUnion_movedFace_hulls P, biUnion_eq_iUnion]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun _ => (Face.isCompact_hull _).isClosed) fun j => ?_
  exact (D.movedFace x j).heightPlane.continuous.continuousOn.congr
    (H.circleLift_eqOn_movedFace P j.property)

theorem circleLift_eventuallyEq_of_unique_face
    (hu : ∀ k ∈ D.equalityFaces i, y ∈ (D.movedFace x k).hull → k = j) :
    D.circleLift i x =ᶠ[𝓝[D.circleHull i x] y] (D.movedFace x j).heightPlane := by
  have hn := (locallyFinite_of_finite fun k => (D.movedFace x k).hull).eventually_subset
    (fun _ => (Face.isCompact_hull _).isClosed) y
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with z hz hsub
  obtain ⟨k, hk, hzk⟩ := (H.mem_circleHull_iff_exists_movedFace P).mp hz
  rw [← hu k hk (hsub hzk)]
  exact H.circleLift_eqOn_movedFace P hk hzk

variable (Q : D.StrictPlacement (D.withPoints x))
include Q

theorem circleLift_eqOn_max_of_hinge (hj : j ∈ D.equalityFaces i) (hk : k ∈ D.equalityFaces i)
    (hJ : J ∈ D.hinges) (hjk : D.HingeBetween j k J) :
    EqOn (D.circleLift i x) (fun z => max ((D.movedFace x j).heightPlane z)
      ((D.movedFace x k).heightPlane z)) ((D.movedFace x j).hull ∪ (D.movedFace x k).hull) := by
  rintro z (hz | hz)
  · exact (H.circleLift_eqOn_movedFace P hj hz).trans
      (max_eq_left (Q.movedFace_heightPlane_le_of_hinge hJ hjk hz)).symm
  · exact (H.circleLift_eqOn_movedFace P hk hz).trans
      (max_eq_right (Q.movedFace_heightPlane_le_of_hinge hJ hjk.symm hz)).symm

theorem circleLift_eventuallyEq_max_of_hinge (hj : j ∈ D.equalityFaces i)
    (hk : k ∈ D.equalityFaces i) (hJ : J ∈ D.hinges) (hjk : D.HingeBetween j k J)
    (hy : y ∈ openSegment ℝ (x J.before.src) (x J.before.dst)) :
    D.circleLift i x =ᶠ[𝓝 y] fun z =>
      max ((D.movedFace x j).heightPlane z) ((D.movedFace x k).heightPlane z) :=
  (H.circleLift_eqOn_max_of_hinge P Q hj hk hJ hjk).eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp ((H.movedFace_hulls_of_hinge P hj hk hJ hjk).2 hy))

theorem exists_circleLift_eventuallyEq_max (hj : j ∈ D.equalityFaces i)
    (hy : y ∈ (D.movedFace x j).hull) (hs : y ∉ x '' D.circleVertices i) :
    ∃ k ∈ D.equalityFaces i, y ∈ (D.movedFace x k).hull ∧
      D.circleLift i x =ᶠ[𝓝[D.circleHull i x] y] fun z =>
        max ((D.movedFace x j).heightPlane z) ((D.movedFace x k).heightPlane z) := by
  by_cases hu : ∀ k ∈ D.equalityFaces i, y ∈ (D.movedFace x k).hull → k = j
  · refine ⟨j, hj, hy, ?_⟩
    simpa only [max_self] using H.circleLift_eventuallyEq_of_unique_face P hu
  push Not at hu
  obtain ⟨k, hk, hyk, hne⟩ := hu
  rcases (H.mem_movedFace_hull_inter_iff P hj hk hne.symm).mp ⟨hy, hyk⟩ with
    ⟨u, hu, rfl⟩ | ⟨J, hJ, hjk, ho⟩
  · exact (hs ⟨u, H.mem_equalityFaces_iff_faceVertices_subset.mp hj hu.1, rfl⟩).elim
  exact ⟨k, hk, hyk, (H.circleLift_eventuallyEq_max_of_hinge P Q hj hk hJ hjk ho).filter_mono
    nhdsWithin_le_nhds⟩

theorem circleLift_local_lower (hj : j ∈ D.equalityFaces i) (hy : y ∈ (D.movedFace x j).hull)
    (hs : y ∉ x '' D.circleVertices i) :
    D.circleLift i x y = (D.movedFace x j).heightPlane y ∧
      ∀ᶠ z in 𝓝[D.circleHull i x] y, (D.movedFace x j).heightPlane z ≤ D.circleLift i x z := by
  obtain ⟨_, _, _, he⟩ := H.exists_circleLift_eventuallyEq_max P Q hj hy hs
  refine ⟨H.circleLift_eqOn_movedFace P hj hy, ?_⟩
  filter_upwards [he] with z hz
  exact (le_max_left ..).trans_eq hz.symm

theorem circleLift_lineMap_local_lower (hy : y ∈ D.circleHull i x) (hz : z ∈ D.circleHull i x)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hs : lineMap y z t ∉ x '' D.circleVertices i) :
    ∃ m : ℝ, ∀ᶠ r in 𝓝 t, D.circleLift i x (lineMap y z t) + (r - t) * m ≤
      D.circleLift i x (lineMap y z r) := by
  have hc : Convex ℝ (D.circleHull i x) := convex_convexHull ℝ _
  obtain ⟨j, hj, hm⟩ := (H.mem_circleHull_iff_exists_movedFace P).mp
    (hc.lineMap_mem hy hz (mem_Icc_of_Ioo ht))
  obtain ⟨he, hl⟩ := H.circleLift_local_lower P Q hj hm hs
  have htend : Tendsto (lineMap y z) (𝓝 t) (𝓝[D.circleHull i x] (lineMap y z t)) := by
    rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)]
    exact AffineMap.lineMap_continuous.continuousWithinAt.tendsto_nhdsWithin
      (hc.mapsTo_lineMap hy hz)
  refine ⟨(D.movedFace x j).heightPlane.contLinear (z - y), ?_⟩
  filter_upwards [htend.eventually hl] with r hr
  rw [he, ← Face.heightPlane_lineMap_shift]
  exact hr

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
