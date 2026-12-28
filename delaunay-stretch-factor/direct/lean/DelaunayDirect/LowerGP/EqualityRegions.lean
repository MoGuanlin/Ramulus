module

public import DelaunayDirect.LowerGP.EmptyCircle
public import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Strict.Extreme

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.RhombusSort

open Set EuclideanGeometry

variable {n : ℕ} {S : CoreStrip n} (D : RhombusSort S) (i : Fin D.faces.length)

def circleSites : Set Point :=
  (D.sitePoints : Set Point) ∩ (((D.faces.get i).map D.site).circumcircle : Set Point)

def circleVertices : Set D.Vertex :=
  (fun u => (D.site u).point) ⁻¹' (((D.faces.get i).map D.site).circumcircle : Set Point)

def equalityFaces : Set (Fin D.faces.length) :=
  {j | ((D.faces.get i).map D.site).heightPlane = ((D.faces.get j).map D.site).heightPlane}

theorem cospherical_circleSites : Cospherical (D.circleSites i) :=
  ((D.faces.get i).map D.site).circumcircle.cospherical.subset inter_subset_right

theorem affineIndependent_circleSites {x y z : Point}
    (hx : x ∈ D.circleSites i) (hy : y ∈ D.circleSites i) (hz : z ∈ D.circleSites i)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    AffineIndependent ℝ ![x, y, z] :=
  (D.cospherical_circleSites i).affineIndependent_of_mem_of_ne hx hy hz hxy hxz hyz

variable {D i} {j k : Fin D.faces.length} {u v t : D.Vertex} {x : Point}

theorem site_mem_circleSites_iff : (D.site u).point ∈ D.circleSites i ↔ u ∈ D.circleVertices i := by
  rw [circleSites, coe_sitePoints, mem_inter_iff, and_iff_right (Set.mem_range_self u)]
  rfl

namespace Sorted

variable {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem mem_circleVertices_iff :
    u ∈ D.circleVertices i ↔ (D.site u).point ∈ D.equalityRegion i :=
  H.site_mem_circumcircle_iff i u

theorem mem_equalityFaces_iff_face_hull_subset :
    j ∈ D.equalityFaces i ↔ ((D.faces.get j).map D.site).hull ⊆ D.equalityRegion i := by
  constructor
  · intro hj
    rw [(H.equalityRegion_eq_iff i j).mpr hj]
    exact H.face_hull_subset_equalityRegion j
  · intro hs
    obtain ⟨x, hx⟩ := (H.built.ok.1 _ (D.faces.get_mem j)).1.interior_hull_nonempty
    exact (H.mem_equalityRegion_iff_of_mem_face_interior hx).mp (hs (interior_subset hx))

theorem mem_equalityFaces_iff_faceVertices_subset :
    j ∈ D.equalityFaces i ↔ D.faceVertices j ⊆ D.circleVertices i := by
  rw [H.mem_equalityFaces_iff_face_hull_subset, D.face_hull_eq_convexHull_faceVertices,
    (H.convex_equalityRegion i).convexHull_subset_iff, image_subset_iff]
  exact forall_congr' fun _ => imp_congr_right fun _ => H.mem_circleVertices_iff.symm

theorem mem_equalityFaces_iff_of_hinge (hj : j ∈ D.equalityFaces i)
    {J : Hinge D.Vertex} (hJ : J ∈ D.hinges) (hjk : D.HingeBetween j k J) :
    k ∈ D.equalityFaces i ↔ J.angleSum D.site = Real.pi := by
  rw [equalityFaces, mem_ofPred_eq, ← H.equalityRegion_eq_iff,
    (H.equalityRegion_eq_iff i j).mpr hj, H.hinge_equalityRegion_eq_iff hJ hjk]

theorem affineIndependent_circleVertices
    (hu : u ∈ D.circleVertices i) (hv : v ∈ D.circleVertices i) (ht : t ∈ D.circleVertices i)
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    AffineIndependent ℝ ![(D.site u).point, (D.site v).point, (D.site t).point] :=
  D.affineIndependent_circleSites i (site_mem_circleSites_iff.mpr hu)
    (site_mem_circleSites_iff.mpr hv) (site_mem_circleSites_iff.mpr ht)
    (H.site_point_injective.ne huv) (H.site_point_injective.ne hut) (H.site_point_injective.ne hvt)

end Sorted

end DelaunayDirect.LowerGP.RhombusSort
