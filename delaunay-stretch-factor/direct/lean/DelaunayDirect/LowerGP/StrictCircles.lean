module

public import DelaunayDirect.LowerGP.CircleConvex

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set Filter Topology

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {x : D.Vertex → Point} {i : Fin D.faces.length} {u : D.Vertex}

structure StrictCircles (D : RhombusSort S) (x : D.Vertex → Point) : Prop where
  placement : D.StrictPlacement (D.withPoints x)
  outside : ∀ (i : Fin D.faces.length) (u : D.Vertex), u ∉ D.faceVertices i →
    (D.movedFace x i).circumcircle.radius < dist (x u) (D.movedFace x i).circumcenter

namespace StrictCircles

variable (C : D.StrictCircles x)
include C

theorem clockwise (i : Fin D.faces.length) : (D.movedFace x i).Clockwise :=
  C.placement.clockwise (D.faces.get_mem i)

theorem heightPlane_lt_norm_sq (hu : u ∉ D.faceVertices i) :
    (D.movedFace x i).heightPlane (x u) < ‖x u‖ ^ 2 :=
  ((D.movedFace x i).circumcircle_radius_lt_dist_iff _).mp (C.outside i u hu)

theorem heightPlane_eq_norm_sq_iff :
    (D.movedFace x i).heightPlane (x u) = ‖x u‖ ^ 2 ↔ u ∈ D.faceVertices i := by
  refine ⟨fun he => by_contra fun hu => (C.heightPlane_lt_norm_sq hu).ne he, ?_⟩
  rintro ⟨G, hg, rfl⟩
  rw [← Face.heightPlane_map_eq_of_mem_sides hg (C.clockwise i)]
  exact (G.map (D.withPoints x)).heightPlane_src

theorem mem_circumcircle_iff :
    x u ∈ (D.movedFace x i).circumcircle ↔ u ∈ D.faceVertices i := by
  rw [Face.mem_circumcircle_iff, C.heightPlane_eq_norm_sq_iff]

theorem injective (B : Built h k D) : Function.Injective x := by
  intro u v he
  obtain ⟨i, G, hg, rfl⟩ := B.incidentFaces_nonempty u
  have hv : v ∈ D.faceVertices i := by
    rw [← C.mem_circumcircle_iff, ← he]
    exact C.mem_circumcircle_iff.mpr ⟨G, hg, rfl⟩
  have hc := C.placement.clockwise_side G (mem_faceSides_of_mem_sides (D.faces.get_mem i) hg)
  rcases (mem_incidentFaces_iff_of_mem_sides hg).mp hv with rfl | rfl | rfl
  · rfl
  · exact (hc.src_point_ne_dst_point he).elim
  · exact (hc.rot.rot.src_point_ne_dst_point he.symm).elim

end StrictCircles

theorem eventually_preserve_circumcircle_tests (D : RhombusSort S) {x : D.Vertex → Point}
    (hc : ∀ i, (D.movedFace x i).Clockwise) :
    ∀ᶠ y in 𝓝 x, ∀ i u,
      (D.movedFace x i).circumcircle.radius < dist (x u) (D.movedFace x i).circumcenter →
      (D.movedFace y i).circumcircle.radius < dist (y u) (D.movedFace y i).circumcenter := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun u =>
    eventually_imp_distrib_left.mpr fun hlt => ?_
  have ht := (D.faces.get i).tendstoPoints_map (p := D.withPoints) (s := D.withPoints x)
    (fun v => (continuous_apply v).tendsto x)
  exact ht.eventually_radius_lt_dist (hc i) ((continuous_apply u).tendsto x) hlt

theorem Built.isOpen_strictCircles (B : Built h k D) :
    IsOpen {x : D.Vertex → Point | D.StrictCircles x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change D.StrictCircles x at hx
  filter_upwards [B.isOpen_strictPlacement.mem_nhds hx.placement,
    D.eventually_preserve_circumcircle_tests hx.clockwise] with y hy ht
  exact ⟨hy, fun i u hu => ht i u (hx.outside i u hu)⟩

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem eventually_outside_circleVertices :
    ∀ᶠ x in 𝓝 (fun u => (D.site u).point), ∀ i u, u ∉ D.circleVertices i →
      (D.movedFace x i).circumcircle.radius < dist (x u) (D.movedFace x i).circumcenter := by
  have hc (i : Fin D.faces.length) : (D.movedFace (fun u => (D.site u).point) i).Clockwise :=
    (H.built.ok.1 _ (D.faces.get_mem i)).1
  filter_upwards [D.eventually_preserve_circumcircle_tests hc] with x hx i u hu
  exact hx i u ((H.circumcircle_radius_lt_dist_iff_notMem_equalityRegion i u).mpr
    (mt H.mem_circleVertices_iff.mpr hu))

theorem eventually_strictCircles_of_strictPlacement :
    ∀ᶠ x in 𝓝 (fun u => (D.site u).point), D.StrictPlacement (D.withPoints x) →
      D.StrictCircles x := by
  filter_upwards [H.eventually_outside_circleVertices, H.eventually_circleOrder] with x hx hp Q
  refine ⟨Q, fun i u hu => ?_⟩
  by_cases hm : u ∈ D.circleVertices i
  · exact H.movedFace_circumcircle_radius_lt_dist_of_mem_circleVertices (hp i) Q
      (show i ∈ D.equalityFaces i from rfl) hm hu
  exact hx i u hm

theorem eventually_motion_strictCircles :
    ∀ᶠ e in 𝓝[>] 0, D.StrictCircles (fun u => (D.motion e u).point) := by
  filter_upwards [H.built.tendsto_motion_points.eventually
    H.eventually_strictCircles_of_strictPlacement, H.built.eventually_motion] with e ht he
  exact ht (by rwa [H.built.withPoints_motion])

theorem exists_open_motion_strictCircles {U : Set (D.Vertex → Point)}
    (hU : U ∈ 𝓝 (fun u => (D.site u).point)) :
    ∃ W : Set (D.Vertex → Point), IsOpen W ∧ W ⊆ U ∧
      (∀ᶠ e in 𝓝[>] 0, (fun u => (D.motion e u).point) ∈ W) ∧
      ∀ x ∈ W, D.StrictCircles x ∧ ∀ i, D.CircleOrder i x := by
  obtain ⟨W, ho, hw, hm, hp⟩ := H.exists_open_motion_circleOrder hU
  refine ⟨_, ho.inter H.built.isOpen_strictCircles, inter_subset_left.trans hw,
    hm.and H.eventually_motion_strictCircles, ?_⟩
  exact fun x hx => ⟨hx.2, (hp x hx.1).2⟩

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
