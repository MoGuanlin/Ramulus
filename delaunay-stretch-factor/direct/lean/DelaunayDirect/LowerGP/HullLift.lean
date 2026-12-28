module

public import DelaunayDirect.LowerGP.HingeLift
import Mathlib.Topology.LocallyFinite

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set Filter Topology

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {i j : Fin D.faces.length} {u : D.Vertex} {G : Face D.Vertex}
    {J : Hinge D.Vertex} {x y : Point}

theorem Built.heightPlane_site_of_incident (B : Built h k D) (hi : i ∈ D.incidentFaces u) :
    ((D.faces.get i).map D.site).heightPlane (D.site u).point = ‖(D.site u).point‖ ^ 2 := by
  obtain ⟨G, hg, rfl⟩ := hi
  rw [← B.heightPlane_eq_of_mem_sides hg]
  exact (G.map D.site).heightPlane_src

private theorem planes_eqOn_convexHull {s : Set Point} {f g : Point →ᴬ[ℝ] ℝ}
    (he : EqOn f g s) : EqOn f g (convexHull ℝ s) :=
  (AffineMap.eqOn_affineSpan (f := f.toAffineMap) (g := g.toAffineMap) he).mono
    (convexHull_subset_affineSpan s)

open scoped Classical in
def hullLift (D : RhombusSort S) (x : Point) : ℝ :=
  if hx : ∃ i : Fin D.faces.length, x ∈ ((D.faces.get i).map D.site).hull then
    ((D.faces.get hx.choose).map D.site).heightPlane x
  else 0

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem heightPlane_eqOn_face_hull_inter (i j : Fin D.faces.length) :
    EqOn ((D.faces.get i).map D.site).heightPlane ((D.faces.get j).map D.site).heightPlane
      (((D.faces.get i).map D.site).hull ∩ ((D.faces.get j).map D.site).hull) := by
  rw [H.face_hull_inter]
  apply planes_eqOn_convexHull
  rintro _ ⟨u, hu, rfl⟩
  exact (H.built.heightPlane_site_of_incident hu.1).trans
    (H.built.heightPlane_site_of_incident hu.2).symm

theorem hullLift_eqOn_face (i : Fin D.faces.length) :
    EqOn D.hullLift ((D.faces.get i).map D.site).heightPlane ((D.faces.get i).map D.site).hull := by
  intro x hx
  have hm : ∃ j : Fin D.faces.length, x ∈ ((D.faces.get j).map D.site).hull := ⟨i, hx⟩
  rw [hullLift, dite_eq_left hm]
  exact H.heightPlane_eqOn_face_hull_inter hm.choose i ⟨hm.choose_spec, hx⟩

theorem hullLift_site (u : D.Vertex) : D.hullLift (D.site u).point = ‖(D.site u).point‖ ^ 2 := by
  obtain ⟨i, hi⟩ := H.built.incidentFaces_nonempty u
  exact (H.hullLift_eqOn_face i (site_mem_face_hull_of_incident hi)).trans
    (H.built.heightPlane_site_of_incident hi)

theorem continuousOn_hullLift : ContinuousOn D.hullLift (boundaryHull D.site D.boundary) := by
  rw [H.boundaryHull_eq_iUnion_face_hulls]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun _ => (Face.isCompact_hull _).isClosed) fun i => ?_
  exact ((D.faces.get i).map D.site).heightPlane.continuous.continuousOn.congr
    (H.hullLift_eqOn_face i)

theorem hullLift_eqOn_max_of_hinge (hJ : J ∈ D.hinges) (hij : D.HingeBetween i j J) :
    EqOn D.hullLift (fun y => max (((D.faces.get i).map D.site).heightPlane y)
      (((D.faces.get j).map D.site).heightPlane y))
      (((D.faces.get i).map D.site).hull ∪ ((D.faces.get j).map D.site).hull) := by
  rintro y (hi | hj)
  · exact (H.hullLift_eqOn_face i hi).trans
      (max_eq_left (H.built.hinge_heightPlane_le hJ hij hi)).symm
  · exact (H.hullLift_eqOn_face j hj).trans
      (max_eq_right (H.built.hinge_heightPlane_le hJ hij.symm hj)).symm

theorem hullLift_eventuallyEq_max_of_hinge (hJ : J ∈ D.hinges) (hij : D.HingeBetween i j J)
    (hx : x ∈ openSegment ℝ (D.site J.before.src).point (D.site J.before.dst).point) :
    D.hullLift =ᶠ[𝓝 x] fun y => max (((D.faces.get i).map D.site).heightPlane y)
      (((D.faces.get j).map D.site).heightPlane y) := by
  refine (H.hullLift_eqOn_max_of_hinge hJ hij).eventuallyEq_of_mem ?_
  have hm := mem_interior_iff_mem_nhds.mp ((H.built.hinge_hulls hJ).2 hx)
  rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · rwa [Face.hull_map_eq_of_mem_sides hi D.site, Face.hull_map_eq_of_mem_sides hj D.site] at hm
  · rwa [Face.hull_map_eq_of_mem_sides hj D.site, Face.hull_map_eq_of_mem_sides hi D.site,
      union_comm] at hm

theorem hullLift_eventuallyEq_of_unique_face
    (hu : ∀ j : Fin D.faces.length, x ∈ ((D.faces.get j).map D.site).hull → j = i) :
    D.hullLift =ᶠ[𝓝[boundaryHull D.site D.boundary] x] ((D.faces.get i).map D.site).heightPlane := by
  have hn := (locallyFinite_of_finite fun j : Fin D.faces.length =>
    ((D.faces.get j).map D.site).hull).eventually_subset
      (fun _ => (Face.isCompact_hull _).isClosed) x
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with y hy hsub
  obtain ⟨j, hj⟩ := H.mem_boundaryHull_iff_exists_face_index.mp hy
  rw [← hu j (hsub hj)]
  exact H.hullLift_eqOn_face j hj

theorem exists_hullLift_eventuallyEq_max (hi : x ∈ ((D.faces.get i).map D.site).hull)
    (hs : x ∉ D.sitePoints) :
    ∃ j : Fin D.faces.length, x ∈ ((D.faces.get j).map D.site).hull ∧
      D.hullLift =ᶠ[𝓝[boundaryHull D.site D.boundary] x] fun y =>
        max (((D.faces.get i).map D.site).heightPlane y)
          (((D.faces.get j).map D.site).heightPlane y) := by
  by_cases hu : ∀ j : Fin D.faces.length, x ∈ ((D.faces.get j).map D.site).hull → j = i
  · refine ⟨i, hi, ?_⟩
    simpa only [max_self] using H.hullLift_eventuallyEq_of_unique_face hu
  push Not at hu
  obtain ⟨j, hj, hne⟩ := hu
  rcases (H.mem_face_hull_inter_iff hne.symm).mp ⟨hi, hj⟩ with ⟨u, _, rfl⟩ | ⟨J, hJ, hij, hx⟩
  · exact (hs (H.vertexEquiv u).property).elim
  · exact ⟨j, hj, (H.hullLift_eventuallyEq_max_of_hinge hJ hij hx).filter_mono nhdsWithin_le_nhds⟩

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
