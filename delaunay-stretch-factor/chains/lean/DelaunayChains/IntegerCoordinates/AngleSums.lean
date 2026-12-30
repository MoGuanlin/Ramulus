module

public import DelaunayChains.IntegerCoordinates.DirectionArcs
import Mathlib.Geometry.Euclidean.Triangle

@[expose] public noncomputable section

namespace DelaunayChains.IntegerCoordinates
open Finset MeasureTheory Real
open scoped EuclideanGeometry

variable {T : Triangle} {p a b : Pt}

theorem other_vertices (hp : p ∈ T.vertices) :
    ∃ a b : Pt, (T.vertices : Set Pt) = {p, a, b} := by
  classical
  obtain ⟨a, b, _, he⟩ := card_eq_two.mp
    (show (T.vertices.erase p).card = 2 by rw [card_erase_of_mem hp, T.card_vertices])
  exact ⟨a, b, by rw [← insert_erase hp, he, coe_insert, coe_insert, coe_singleton]⟩

def faceAngle (T : Triangle) (p : Pt) : ℝ := volume.real (directions p T.region)

private theorem faceAngle_spec (he : (T.vertices : Set Pt) = {p, a, b}) :
    MeasurableSet (directions p T.region) ∧ faceAngle T p = ∠ a p b ∧
      faceAngle T p ∈ Set.Ioo 0 π := by
  have hn : ¬Collinear ℝ ({a, p, b} : Set Pt) := by
    rw [Set.insert_comm, ← he]
    exact T.noncollinear
  obtain ⟨hm, hangle⟩ := directions_triangle hn
  rw [faceAngle, Triangle.region, he, hangle]
  exact ⟨hm, rfl, EuclideanGeometry.angle_pos_of_not_collinear hn,
    EuclideanGeometry.angle_lt_pi_of_not_collinear hn⟩

theorem faceAngle_eq (he : (T.vertices : Set Pt) = {p, a, b}) : faceAngle T p = ∠ a p b :=
  (faceAngle_spec he).2.1

theorem measurableSet_directions_region (hp : p ∈ T.vertices) :
    MeasurableSet (directions p T.region) := by
  obtain ⟨a, b, he⟩ := other_vertices hp
  exact (faceAngle_spec he).1

theorem faceAngle_mem (hp : p ∈ T.vertices) : faceAngle T p ∈ Set.Ioo 0 π := by
  obtain ⟨a, b, he⟩ := other_vertices hp
  exact (faceAngle_spec he).2.2

theorem sum_faceAngle (T : Triangle) : ∑ p ∈ T.vertices, faceAngle T p = π := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.mp T.card_vertices
  have hv : (T.vertices : Set Pt) = {a, b, c} := by rw [he, coe_insert, coe_insert, coe_singleton]
  have hb : (T.vertices : Set Pt) = {b, c, a} := by rw [hv, Set.insert_comm a, Set.pair_comm a]
  have hc : (T.vertices : Set Pt) = {c, a, b} := by rw [hv, Set.pair_comm b, Set.insert_comm a]
  rw [he, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton,
    faceAngle_eq hv, faceAngle_eq hb, faceAngle_eq hc, add_comm (∠ c b a), ← add_assoc]
  exact EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab

variable {S : Finset Pt} (D : DelaunayTriangulation S)

def incidentFaces (p : Pt) : Finset Triangle := D.triangles.filter (p ∈ ·.vertices)

@[simp] theorem mem_incidentFaces : T ∈ incidentFaces D p ↔ T ∈ D.triangles ∧ p ∈ T.vertices :=
  mem_filter

theorem sum_incidentFaces {M : Type*} [AddCommMonoid M] (f : Triangle → Pt → M) :
    (∑ p ∈ S, ∑ T ∈ incidentFaces D p, f T p) =
      ∑ T ∈ D.triangles, ∑ p ∈ T.vertices, f T p := by
  simp_rw [incidentFaces, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have he : S.filter (· ∈ T.vertices) = T.vertices := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun h => D.vertices_subset T hT h))
  rw [← sum_filter, he]

theorem sum_card_incidentFaces :
    ∑ p ∈ S, (incidentFaces D p).card = 3 * D.triangles.card := by
  simpa [Triangle.card_vertices, Nat.mul_comm] using sum_incidentFaces D (fun _ _ => (1 : ℕ))

def angleSum (p : Pt) : ℝ := ∑ T ∈ incidentFaces D p, faceAngle T p

theorem sum_angleSum : ∑ p ∈ S, angleSum D p = π * D.triangles.card := by
  unfold angleSum
  rw [sum_incidentFaces]
  simp [sum_faceAngle, mul_comm]

end DelaunayChains.IntegerCoordinates
