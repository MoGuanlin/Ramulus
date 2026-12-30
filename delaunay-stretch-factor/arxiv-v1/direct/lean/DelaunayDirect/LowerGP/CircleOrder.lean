module

public import DelaunayDirect.LowerGP.EqualityRegions
public import DelaunayDirect.LowerGP.RhombusMotion
import Mathlib.Analysis.Convex.Strict.Extreme

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology EuclideanGeometry

theorem orient_eq_zero_iff_collinear {a b c : Point} :
    orient a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set Point) := by
  have hs : Real.sin (∠ a b c) * (‖a - b‖ * ‖c - b‖) = |orient a b c| := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      InnerProductGeometry.sin_angle_mul_norm_mul_norm, gram_eq_det₂_sq, ← orient,
      orient_swap_left, Real.sqrt_sq_eq_abs, abs_neg]
  rw [← abs_eq_zero, ← hs, mul_eq_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero,
    sub_eq_zero, sub_eq_zero, collinear_iff_eq_or_eq_or_sin_eq_zero, or_comm, or_assoc]

theorem orient_ne_zero_iff_affineIndependent {a b c : Point} :
    orient a b c ≠ 0 ↔ AffineIndependent ℝ ![a, b, c] := by
  rw [ne_eq, orient_eq_zero_iff_collinear, affineIndependent_iff_not_collinear_set]

theorem dist_lt_diameter_of_ne {c : Sphere Point} {a b y : Point}
    (hd : c.IsDiameter a b) (hy : y ∈ c) (hne : a ≠ y) :
    dist y b < dist a b := by
  rw [hd.dist_left_right]
  refine lt_of_le_of_ne ?_ fun he => hne (hd.left_eq_of_isDiameter
    (Sphere.isDiameter_iff_mem_and_mem_and_dist.mpr ⟨hy, hd.right_mem, he⟩))
  simpa only [mem_sphere.mp hy, mem_sphere'.mp hd.right_mem, two_mul] using
    dist_triangle y c.center b

theorem extremePoints_of_farthest {ι : Type*} {s : Set ι} {x o : ι → Point}
    (hf : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → dist (x v) (o u) < dist (x u) (o u)) :
    InjOn x s ∧ (convexHull ℝ (x '' s)).extremePoints ℝ = x '' s := by
  constructor
  · intro u hu v hv he
    by_contra hn
    exact (hf u hu v hv hn).ne (congrArg (fun y => dist y (o u)) he.symm)
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨u, hu, rfl⟩
  have hb : convexHull ℝ (x '' s) ⊆ Metric.closedBall (o u) (dist (x u) (o u)) := by
    refine convexHull_min ?_ (convex_closedBall ..)
    rintro _ ⟨v, hv, rfl⟩
    rw [Metric.mem_closedBall]
    rcases eq_or_ne u v with rfl | hn
    · exact le_rfl
    exact (hf u hu v hv hn).le
  exact inter_extremePoints_subset_extremePoints_of_subset hb
    ⟨subset_convexHull ℝ _ (mem_image_of_mem x hu),
      StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ (Metric.mem_sphere.mpr rfl)⟩

theorem eventually_extremePoints_of_mem_sphere {ι : Type*} {s : Set ι} (hs : s.Finite)
    {p : ι → Point} (hp : InjOn p s) {c : Sphere Point} (hc : ∀ u ∈ s, p u ∈ c) :
    ∀ᶠ x in 𝓝 p, InjOn x s ∧ (convexHull ℝ (x '' s)).extremePoints ℝ = x '' s := by
  let o := fun u => Equiv.pointReflection c.center (p u)
  have hf : ∀ᶠ x in 𝓝 p, ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      dist (x v) (o u) < dist (x u) (o u) := by
    refine hs.eventually_all.mpr fun u hu => hs.eventually_all.mpr fun v hv =>
      eventually_all.mpr fun hn => ?_
    have hd : c.IsDiameter (p u) (o u) := ⟨hc u hu, midpoint_pointReflection_right ..⟩
    have ht (w : ι) : Tendsto (fun x : ι → Point => dist (x w) (o u)) (𝓝 p)
        (𝓝 (dist (p w) (o u))) :=
      ((continuous_apply w).tendsto p).dist tendsto_const_nhds
    exact (ht v).eventually_lt (ht u) (dist_lt_diameter_of_ne hd (hc v hv) (hp.ne hu hv hn))
  exact hf.mono fun _ hx => extremePoints_of_farthest hx

namespace RhombusSort

variable {n : ℕ} {S : CoreStrip n} (D : RhombusSort S) (i : Fin D.faces.length)

structure CircleOrder (x : D.Vertex → Point) : Prop where
  injOn : InjOn x (D.circleVertices i)
  extremePoints : (convexHull ℝ (x '' D.circleVertices i)).extremePoints ℝ = x '' D.circleVertices i
  orient_mul_pos : ∀ {u v t : D.Vertex}, u ∈ D.circleVertices i → v ∈ D.circleVertices i →
    t ∈ D.circleVertices i → u ≠ v → u ≠ t → v ≠ t →
    0 < orient (D.site u).point (D.site v).point (D.site t).point * orient (x u) (x v) (x t)

variable {D i} {x : D.Vertex → Point} {u v t : D.Vertex}

namespace CircleOrder

variable (P : D.CircleOrder i x)
include P

theorem convexIndependent :
    ConvexIndependent ℝ fun u : D.circleVertices i => x u := by
  have hi : Function.Injective fun u : D.circleVertices i => x u := P.injOn.injective
  rw [← hi.convexIndependent_iff_set, ← image_eq_range x, ← P.extremePoints]
  exact (convex_convexHull ℝ _).convexIndependent_extremePoints

theorem mem_convexHull_iff {s : Set D.Vertex} (hs : s ⊆ D.circleVertices i)
    (hu : u ∈ D.circleVertices i) :
    x u ∈ convexHull ℝ (x '' s) ↔ u ∈ s := by
  have he := congrArg (Set.image x) (Subtype.coe_image_of_subset hs)
  rw [image_image] at he
  rw [← he]
  exact P.convexIndependent.mem_convexHull_iff _ ⟨u, hu⟩

theorem orient_ne_zero (hu : u ∈ D.circleVertices i) (hv : v ∈ D.circleVertices i)
    (ht : t ∈ D.circleVertices i) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    orient (x u) (x v) (x t) ≠ 0 :=
  right_ne_zero_of_mul (P.orient_mul_pos hu hv ht huv hut hvt).ne'

theorem orient_neg_iff (hu : u ∈ D.circleVertices i) (hv : v ∈ D.circleVertices i)
    (ht : t ∈ D.circleVertices i) :
    orient (x u) (x v) (x t) < 0 ↔
      orient (D.site u).point (D.site v).point (D.site t).point < 0 := by
  rcases eq_or_ne u v with rfl | huv
  · simp [orient, det₂]
  rcases eq_or_ne u t with rfl | hut
  · simp [orient, det₂]
  rcases eq_or_ne v t with rfl | hvt
  · simp [orient, det₂, mul_comm]
  rcases mul_pos_iff.mp (P.orient_mul_pos hu hv ht huv hut hvt) with ⟨ho, hx⟩ | ⟨ho, hx⟩
  · exact iff_of_false hx.not_gt ho.not_gt
  exact iff_of_true hx ho

theorem orient_pos_iff (hu : u ∈ D.circleVertices i) (hv : v ∈ D.circleVertices i)
    (ht : t ∈ D.circleVertices i) :
    0 < orient (x u) (x v) (x t) ↔
      0 < orient (D.site u).point (D.site v).point (D.site t).point := by
  simpa only [orient_swap_left (x u), orient_swap_left (D.site u).point, neg_lt_zero] using
    P.orient_neg_iff hv hu ht

end CircleOrder

namespace Sorted

variable {h : ℝ} {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem orient_ne_zero_circleVertices
    (hu : u ∈ D.circleVertices i) (hv : v ∈ D.circleVertices i) (ht : t ∈ D.circleVertices i)
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    orient (D.site u).point (D.site v).point (D.site t).point ≠ 0 :=
  orient_ne_zero_iff_affineIndependent.mpr (H.affineIndependent_circleVertices hu hv ht huv hut hvt)

theorem eventually_circleOrder :
    ∀ᶠ x in 𝓝 (fun u => (D.site u).point), ∀ i, D.CircleOrder i x := by
  refine eventually_all.mpr fun i => ?_
  let p := fun u => (D.site u).point
  have hs := (D.circleVertices i).toFinite
  have he := eventually_extremePoints_of_mem_sphere hs H.site_point_injective.injOn
    (c := ((D.faces.get i).map D.site).circumcircle) (fun _ hu => hu)
  have ho : ∀ᶠ x in 𝓝 p, ∀ u ∈ D.circleVertices i, ∀ v ∈ D.circleVertices i,
      ∀ t ∈ D.circleVertices i, u ≠ v → u ≠ t → v ≠ t →
        0 < orient (p u) (p v) (p t) * orient (x u) (x v) (x t) := by
    refine hs.eventually_all.mpr fun u hu => hs.eventually_all.mpr fun v hv =>
      hs.eventually_all.mpr fun t ht => eventually_all.mpr fun huv =>
      eventually_all.mpr fun hut => eventually_all.mpr fun hvt => ?_
    have hc (a : D.Vertex) := (continuous_apply a).tendsto p
    have hn := H.orient_ne_zero_circleVertices hu hv ht huv hut hvt
    exact ((tendsto_orient (hc u) (hc v) (hc t)).const_mul _).eventually_const_lt
      (mul_self_pos.mpr hn)
  filter_upwards [he, ho] with x hx ha
  exact ⟨hx.1, hx.2, fun hu hv ht => ha _ hu _ hv _ ht⟩

theorem circleOrder_site (i : Fin D.faces.length) :
    D.CircleOrder i (fun u => (D.site u).point) :=
  mem_of_mem_nhds H.eventually_circleOrder i

theorem clockwise_of_circleOrder (P : D.CircleOrder i x) {j : Fin D.faces.length}
    (hj : j ∈ D.equalityFaces i) {G : Face D.Vertex} (hg : G ∈ (D.faces.get j).sides) :
    (G.map (D.withPoints x)).Clockwise := by
  have hs := H.mem_equalityFaces_iff_faceVertices_subset.mp hj
  have hm {u : D.Vertex} (hu : u = G.src ∨ u = G.dst ∨ u = G.apex) : u ∈ D.circleVertices i :=
    hs ((mem_incidentFaces_iff_of_mem_sides hg).mpr hu)
  exact (P.orient_neg_iff (hm (.inl rfl)) (hm (.inr (.inl rfl))) (hm (.inr (.inr rfl)))).mpr
    (H.built.clockwise_of_mem_faceSides (mem_faceSides_of_mem_sides (D.faces.get_mem j) hg))

theorem exists_open_motion_circleOrder {U : Set (D.Vertex → Point)}
    (hU : U ∈ 𝓝 (fun u => (D.site u).point)) :
    ∃ W : Set (D.Vertex → Point), IsOpen W ∧ W ⊆ U ∧
      (∀ᶠ e in 𝓝[>] 0, (fun u => (D.motion e u).point) ∈ W) ∧
      ∀ x ∈ W, D.StrictPlacement (D.withPoints x) ∧ ∀ i, D.CircleOrder i x := by
  obtain ⟨W, ho, hw, hm, hp⟩ := H.built.exists_open_strictPlacement
    (inter_mem hU H.eventually_circleOrder)
  exact ⟨W, ho, hw.trans inter_subset_left, hm, fun x hx => ⟨hp x hx, (hw hx).2⟩⟩

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
