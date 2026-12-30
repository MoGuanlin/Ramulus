module

public import DelaunayDirect.Basic.WeightedGraph
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect
open scoped InnerProductSpace

abbrev Pt := EuclideanSpace ℝ (Fin 2)

def x (p : Pt) : ℝ := p 0
def y (p : Pt) : ℝ := p 1

theorem dist_sq_coordinates (p q : Pt) :
    dist p q ^ 2 = (x p - x q) ^ 2 + (y p - y q) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, x, y]

structure Disk where
  center : Pt
  radius : ℝ
  radius_pos : 0 < radius

namespace Disk

def circle (O : Disk) : Set Pt := Metric.sphere O.center O.radius
def openDisk (O : Disk) : Set Pt := Metric.ball O.center O.radius
def closedDisk (O : Disk) : Set Pt := Metric.closedBall O.center O.radius

def power (O : Disk) (p : Pt) : ℝ := dist p O.center ^ 2 - O.radius ^ 2

variable (O : Disk) (p : Pt)

theorem mem_circle : p ∈ O.circle ↔ dist p O.center = O.radius := Metric.mem_sphere
theorem mem_openDisk : p ∈ O.openDisk ↔ dist p O.center < O.radius := Metric.mem_ball
theorem mem_closedDisk : p ∈ O.closedDisk ↔ dist p O.center ≤ O.radius := Metric.mem_closedBall

theorem power_eq_zero_iff : O.power p = 0 ↔ p ∈ O.circle := by
  rw [power, sub_eq_zero, sq_eq_sq₀ dist_nonneg O.radius_pos.le, mem_circle]

theorem power_neg_iff : O.power p < 0 ↔ p ∈ O.openDisk := by
  rw [power, sub_neg, sq_lt_sq₀ dist_nonneg O.radius_pos.le, mem_openDisk]

theorem power_nonpos_iff : O.power p ≤ 0 ↔ p ∈ O.closedDisk := by
  rw [power, sub_nonpos, sq_le_sq₀ dist_nonneg O.radius_pos.le, mem_closedDisk]

theorem power_sub (O' : Disk) :
    O.power p - O'.power p = 2 * ⟪O'.center - O.center, p⟫_ℝ +
      ‖O.center‖ ^ 2 - O.radius ^ 2 - ‖O'.center‖ ^ 2 + O'.radius ^ 2 := by
  simp only [power, dist_eq_norm, norm_sub_sq_real, inner_sub_left,
    real_inner_comm p O.center, real_inner_comm p O'.center]
  ring

end Disk

structure Triangle where
  vertices : Finset Pt
  card_vertices : vertices.card = 3
  circumdisk : Disk
  on_circle : (vertices : Set Pt) ⊆ circumdisk.circle

namespace Triangle

def region (T : Triangle) : Set Pt := convexHull ℝ (T.vertices : Set Pt)

theorem isClosed_region (T : Triangle) : IsClosed T.region :=
  T.vertices.finite_toSet.isClosed_convexHull ℝ

theorem vertex_mem_region (T : Triangle) {p : Pt} (hp : p ∈ T.vertices) : p ∈ T.region :=
  subset_convexHull ℝ _ hp

theorem noncollinear (T : Triangle) : ¬Collinear ℝ (T.vertices : Set Pt) := by
  classical
  have hc : EuclideanGeometry.Cospherical (T.vertices : Set Pt) :=
    ⟨T.circumdisk.center, T.circumdisk.radius, fun _ hp => T.on_circle hp⟩
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp T.card_vertices
  rw [he, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hc ⊢
  exact affineIndependent_iff_not_collinear_set.mp (hc.affineIndependent_of_ne hab hac hbc)

end Triangle

structure DelaunayTriangulation (S : Finset Pt) where
  triangles : Finset Triangle
  nonempty : triangles.Nonempty
  vertices_subset : ∀ T ∈ triangles, T.vertices ⊆ S
  uses_sites : ∀ p ∈ S, ∃ T ∈ triangles, p ∈ T.vertices
  cover : ∀ p ∈ convexHull ℝ (S : Set Pt), ∃ T ∈ triangles, p ∈ T.region
  common_face : ∀ T ∈ triangles, ∀ U ∈ triangles,
    T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt))
  empty_disk : ∀ T ∈ triangles, ∀ p ∈ S, p ∉ T.circumdisk.openDisk

namespace DelaunayTriangulation

def single (T : Triangle) : DelaunayTriangulation T.vertices where
  triangles := {T}
  nonempty := Finset.singleton_nonempty _
  vertices_subset := by simp
  uses_sites := by simp
  cover := by simp [Triangle.region]
  common_face := by simp [Triangle.region]
  empty_disk := by
    intro U hU p hp
    have hUT := Finset.mem_singleton.mp hU
    subst U
    exact fun h => ((T.circumdisk.mem_openDisk p).mp h).ne
      ((T.circumdisk.mem_circle p).mp (T.on_circle hp))

variable {S : Finset Pt} (D : DelaunayTriangulation S)

include D in
theorem noncollinear : ¬Collinear ℝ (S : Set Pt) := by
  obtain ⟨T, hT⟩ := D.nonempty
  exact fun h => T.noncollinear (h.subset (D.vertices_subset T hT))

theorem power_nonneg {T : Triangle} (hT : T ∈ D.triangles) {p : Pt} (hp : p ∈ S) :
    0 ≤ T.circumdisk.power p :=
  le_of_not_gt fun h => D.empty_disk T hT p hp ((T.circumdisk.power_neg_iff p).mp h)

def graph : SimpleGraph S where
  Adj u v := u ≠ v ∧ ∃ T ∈ D.triangles, u.val ∈ T.vertices ∧ v.val ∈ T.vertices
  symm := ⟨by
    rintro u v ⟨hne, T, hT, hu, hv⟩
    exact ⟨hne.symm, T, hT, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem reachable_of_triangle {T : Triangle} (hT : T ∈ D.triangles) {u v : S}
    (hu : u.val ∈ T.vertices) (hv : v.val ∈ T.vertices) : D.graph.Reachable u v := by
  by_cases h : u = v
  · subst v
    exact .rfl
  · exact SimpleGraph.Adj.reachable (G := D.graph) ⟨h, T, hT, hu, hv⟩

theorem reachable (u v : S) : D.graph.Reachable u v := by
  let P (T : Triangle) := ∃ a : S, a.val ∈ T.vertices ∧ D.graph.Reachable u a
  let unionOf (Q : Triangle → Prop) := ⋃ T ∈ D.triangles, ⋃ (_ : Q T), T.region
  have closed (Q : Triangle → Prop) : IsClosed (unionOf Q) :=
    isClosed_biUnion_finset fun T _ => isClosed_iUnion_of_finite fun _ => T.isClosed_region
  have mem (Q : Triangle → Prop) (p : Pt) :
      p ∈ unionOf Q ↔ ∃ T ∈ D.triangles, Q T ∧ p ∈ T.region := by
    simp only [unionOf, Set.mem_iUnion, exists_prop]
  let N (T : Triangle) := ¬P T
  have covers : convexHull ℝ (S : Set Pt) ⊆ unionOf P ∪ unionOf N := by
    intro p hp
    obtain ⟨T, hT, ht⟩ := D.cover p hp
    by_cases h : P T
    · exact Or.inl ((mem P p).mpr ⟨T, hT, h, ht⟩)
    · exact Or.inr ((mem N p).mpr ⟨T, hT, h, ht⟩)
  obtain ⟨A, hA, hu⟩ := D.uses_sites u u.property
  obtain ⟨B, hB, hv⟩ := D.uses_sites v v.property
  by_contra h
  have hB' : N B := by
    rintro ⟨a, ha, hua⟩
    exact h (hua.trans (D.reachable_of_triangle hB ha hv))
  obtain ⟨p, _, hp, hn⟩ := isPreconnected_closed_iff.mp
    (convex_convexHull ℝ (S : Set Pt)).isPreconnected _ _ (closed P) (closed N) covers
    ⟨u, subset_convexHull ℝ _ u.property,
      (mem P u).mpr ⟨A, hA, ⟨u, hu, .rfl⟩, A.vertex_mem_region hu⟩⟩
    ⟨v, subset_convexHull ℝ _ v.property, (mem N v).mpr ⟨B, hB, hB', B.vertex_mem_region hv⟩⟩
  obtain ⟨T, hT, ⟨a, ha, hua⟩, ht⟩ := (mem P p).mp hp
  obtain ⟨U, hU, hnot, hu'⟩ := (mem N p).mp hn
  have meet : (T.region ∩ U.region).Nonempty := ⟨p, ht, hu'⟩
  rw [D.common_face T hT U hU, convexHull_nonempty_iff] at meet
  obtain ⟨b, hb, hb'⟩ := meet
  exact hnot ⟨⟨b, D.vertices_subset T hT hb⟩, hb', hua.trans (D.reachable_of_triangle hT ha hb)⟩

end DelaunayTriangulation

section Distance

variable {S : Finset Pt} (D : DelaunayTriangulation S) (u v z : S)

def d_D : ℝ := pathDist D.graph dist u v

theorem exists_shortest_d_D : ∃ p : D.graph.Path u v, walkCost dist p.val = d_D D u v :=
  exists_shortest_path dist (fun _ _ => dist_nonneg) (D.reachable u v)

theorem d_D_le_walkCost (p : D.graph.Walk u v) : d_D D u v ≤ walkCost dist p :=
  pathDist_le_walkCost dist (fun _ _ => dist_nonneg) p

theorem label_le_d_D (f : S → ℝ) (h : ∀ a b, D.graph.Adj a b → f b - f a ≤ dist a b) :
    f v - f u ≤ d_D D u v := by
  obtain ⟨p, hp⟩ := exists_shortest_d_D D u v
  rw [← hp]
  exact label_le_walkCost dist f h p.val

theorem dist_le_d_D : dist u v ≤ d_D D u v := by
  have h (a b : S) (_ : D.graph.Adj a b) : dist u b - dist u a ≤ dist a b :=
    sub_le_iff_le_add'.mpr (dist_triangle u a b)
  simpa using label_le_d_D D u v (dist u) h

theorem d_D_nonneg : 0 ≤ d_D D u v := dist_nonneg.trans (dist_le_d_D D u v)

theorem d_D_pos (hne : u ≠ v) : 0 < d_D D u v :=
  (dist_pos.mpr hne).trans_le (dist_le_d_D D u v)

@[simp] theorem d_D_self : d_D D u u = 0 :=
  le_antisymm (by simpa using d_D_le_walkCost D u u .nil) (d_D_nonneg D u u)

theorem d_D_comm : d_D D u v = d_D D v u :=
  pathDist_comm dist (fun _ _ => dist_nonneg) dist_comm (D.reachable u v)

theorem d_D_triangle : d_D D u z ≤ d_D D u v + d_D D v z :=
  pathDist_triangle dist (fun _ _ => dist_nonneg) (D.reachable u v) (D.reachable v z)

theorem d_D_of_adj (h : D.graph.Adj u v) : d_D D u v = dist u v := by
  refine le_antisymm ?_ (dist_le_d_D D u v)
  simpa using d_D_le_walkCost D u v (.cons h .nil)

end Distance

def stretchRatios : Set ℝ :=
  {r | ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
    u ≠ v ∧ d_D D u v / dist u v = r}

theorem one_mem_stretchRatios : 1 ∈ stretchRatios := by
  classical
  let a : Pt := !₂[1, 0]
  let b : Pt := !₂[0, 1]
  let c : Pt := !₂[-1, 0]
  have hab : a ≠ b := fun h => one_ne_zero (congrArg x h)
  have hac : a ≠ c := by
    intro h
    have he : (1 : ℝ) = -1 := congrArg x h
    exact (neg_one_lt_zero.trans zero_lt_one).ne' he
  have hbc : b ≠ c := fun h => one_ne_zero (congrArg y h)
  let O : Disk := ⟨0, 1, zero_lt_one⟩
  have onCircle : (↑({a, b, c} : Finset Pt) : Set Pt) ⊆ O.circle := by
    intro p hp
    apply (O.power_eq_zero_iff p).mp
    rw [Disk.power, dist_sq_coordinates]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [O, a, b, c, x, y]
  let T : Triangle := ⟨{a, b, c}, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩,
    O, onCircle⟩
  let u : T.vertices := ⟨a, by simp [T]⟩
  let v : T.vertices := ⟨b, by simp [T]⟩
  have hne : u ≠ v := fun h => hab (congrArg Subtype.val h)
  let D := DelaunayTriangulation.single T
  have hadj : D.graph.Adj u v := ⟨hne, T, Finset.mem_singleton_self _, u.property, v.property⟩
  refine ⟨_, D, u, v, hne, ?_⟩
  rw [d_D_of_adj D u v hadj, div_self (dist_pos.mpr hne).ne']

def C_D : ℝ := sSup stretchRatios

def DelaunayUpperBound (U : ℝ) : Prop :=
  ∀ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S), d_D D u v ≤ U * dist u v

def DelaunayWitnesses (U : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
    u ≠ v ∧ U - ε < d_D D u v / dist u v

theorem delaunayUpperBound_iff {U : ℝ} :
    DelaunayUpperBound U ↔ U ∈ upperBounds stretchRatios := by
  constructor
  · rintro h _ ⟨S, D, u, v, hne, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hne)).mpr (h S D u v)
  · intro h S D u v
    by_cases he : u = v
    · subst v
      simp
    · exact (div_le_iff₀ (dist_pos.mpr he)).mp (h ⟨S, D, u, v, he, rfl⟩)

theorem C_D_eq_of_bounds {U : ℝ} (upper : DelaunayUpperBound U) (lower : DelaunayWitnesses U) :
    C_D = U := by
  have above (w : ℝ) (hw : w < U) : ∃ r ∈ stretchRatios, w < r := by
    obtain ⟨S, D, u, v, hne, h⟩ := lower (U - w) (sub_pos.mpr hw)
    exact ⟨_, ⟨S, D, u, v, hne, rfl⟩, by simpa using h⟩
  obtain ⟨r, hr, _⟩ := above (U - 1) (sub_lt_self _ zero_lt_one)
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨r, hr⟩
    (fun _ h => delaunayUpperBound_iff.mp upper h) above

end DelaunayDirect
