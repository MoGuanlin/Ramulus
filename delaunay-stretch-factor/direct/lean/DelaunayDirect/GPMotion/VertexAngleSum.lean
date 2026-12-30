module

public import DelaunayDirect.GPMotion.TriangleFormSum
import Mathlib.Geometry.Euclidean.Triangle

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry Filter
open scoped Classical Real Topology

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle} {i u v z : S}
    {p : S → Pt}

def vertexTriangles (D : DelaunayTriangulation S) (i : S) : Finset Triangle :=
  D.triangles.filter fun T => i.val ∈ T.vertices

@[simp] theorem mem_vertexTriangles :
    T ∈ vertexTriangles D i ↔ T ∈ D.triangles ∧ i.val ∈ T.vertices :=
  Finset.mem_filter

theorem exists_incidentTriangle_at_vertex (ht : T ∈ vertexTriangles D i) :
    ∃ u v : S, IncidentTriangle D u v T i.val := by
  obtain ⟨hT, hi⟩ := mem_vertexTriangles.mp ht
  obtain ⟨u, v, z, h⟩ := exists_incidentTriangle_of_mem hT
  have : i = z ∨ i = u ∨ i = v := by
    simpa [h.vertices] using (show i.val ∈ (T.vertices : Set Pt) from hi)
  rcases this with rfl | rfl | rfl
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h.rotate.rotate⟩
  · exact ⟨_, _, h.rotate⟩

def incidenceAngle (e : Sym2 S) (z : S) (p : S → Pt) : ℝ :=
  Sym2.lift ⟨fun u v => ∠ (p u) (p z) (p v), fun _ _ => angle_comm _ _ _⟩ e

@[simp] theorem incidenceAngle_mk (u v z : S) (p : S → Pt) :
    incidenceAngle s(u, v) z p = ∠ (p u) (p z) (p v) := rfl

def edgeAngleSum (D : DelaunayTriangulation S) (e : Sym2 S) (p : S → Pt) : ℝ :=
  ∑ z ∈ edgeOppositeSites D e, incidenceAngle e z p

@[simp] theorem edgeAngleSum_mk (D : DelaunayTriangulation S) (u v : S) :
    edgeAngleSum D s(u, v) = oppositeAngleSum D u v := rfl

def triangleAngleAt (T : Triangle) (i : S) (p : S → Pt) : ℝ :=
  ∑ a ∈ triangleIncidences S T, if a.2 = i then incidenceAngle a.1 a.2 p else 0

theorem IncidentTriangle.triangleAngleAt_eq (h : IncidentTriangle D u v T z.val) (p : S → Pt) :
    triangleAngleAt T z p = ∠ (p u) (p z) (p v) := by
  rw [triangleAngleAt, h.sum_triangleIncidences
    (fun e a => if a = z then incidenceAngle e a p else 0)]
  simp [h.rotate.rotate.ne, h.rotate.ne.symm]

theorem triangleAngleAt_eq_zero (hi : i.val ∉ T.vertices) (p : S → Pt) :
    triangleAngleAt T i p = 0 := by
  refine Finset.sum_eq_zero fun a ha => ite_eq_right fun he => hi ?_
  rw [← he]
  exact (mem_triangleIncidences.mp ha).symm.subset (Set.mem_insert _ _)

def vertexAngleSum (D : DelaunayTriangulation S) (i : S) (p : S → Pt) : ℝ :=
  ∑ T ∈ vertexTriangles D i, triangleAngleAt T i p

theorem vertexAngleSum_eq_sum_triangles (D : DelaunayTriangulation S) (i : S) (p : S → Pt) :
    vertexAngleSum D i p = ∑ T ∈ D.triangles, triangleAngleAt T i p := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun T ht hn => ?_
  exact triangleAngleAt_eq_zero (fun hi => hn (mem_vertexTriangles.mpr ⟨ht, hi⟩)) p

theorem sum_vertexAngleSum_eq_sum_edgeAngleSum (D : DelaunayTriangulation S) (p : S → Pt) :
    ∑ i, vertexAngleSum D i p = ∑ e ∈ D.graph.edgeFinset, edgeAngleSum D e p := by
  simp_rw [vertexAngleSum_eq_sum_triangles, edgeAngleSum]
  rw [Finset.sum_comm, sum_edgeOppositeSites D (fun e z => incidenceAngle e z p)]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold triangleAngleAt
  rw [Finset.sum_comm]
  simp

theorem sum_incidenceAngle (hT : T ∈ D.triangles) (hp : Function.Injective p) :
    ∑ a ∈ triangleIncidences S T, incidenceAngle a.1 a.2 p = π := by
  obtain ⟨u, v, z, h⟩ := exists_incidentTriangle_of_mem hT
  rw [h.sum_triangleIncidences (fun e i => incidenceAngle e i p)]
  exact angle_add_angle_add_angle_eq_pi (p v) (hp.ne h.rotate.ne)

theorem sum_edgeAngleSum_of_injective (D : DelaunayTriangulation S) (hp : Function.Injective p) :
    ∑ e ∈ D.graph.edgeFinset, edgeAngleSum D e p = D.triangles.card * π := by
  unfold edgeAngleSum
  rw [sum_edgeOppositeSites D (fun e z => incidenceAngle e z p),
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ ht => sum_incidenceAngle ht hp

theorem sum_vertexAngleSum_of_injective (D : DelaunayTriangulation S) (hp : Function.Injective p) :
    ∑ i, vertexAngleSum D i p = D.triangles.card * π := by
  rw [sum_vertexAngleSum_eq_sum_edgeAngleSum, sum_edgeAngleSum_of_injective D hp]

private theorem split_incidence (hT : T ∈ D.triangles) (i : S) {a : Sym2 S × S}
    (ha : a ∈ triangleIncidences S T) (x : ℝ) :
    (if i ∈ a.1 then x else 0) + (if a.2 = i then x else 0) =
      if i.val ∈ T.vertices then x else 0 := by
  obtain ⟨e, z⟩ := a
  induction e using Sym2.inductionOn with
  | mk u v =>
    have h := (mem_triangleIncidences_iff hT).mp ha
    have hv : i.val ∈ T.vertices ↔ i = z ∨ i ∈ s(u, v) := by
      rw [← Finset.mem_coe, h.vertices]
      simp
    by_cases hi : i = z
    · subst i
      simp [h.third, h.rotate.ne, h.rotate.rotate.ne.symm]
    · simp [hv, hi, Ne.symm hi]

theorem sum_incidenceFinset_edgeAngleSum_add_vertexAngleSum
    (D : DelaunayTriangulation S) (i : S) (p : S → Pt) :
    (∑ e ∈ D.graph.incidenceFinset i, edgeAngleSum D e p) + vertexAngleSum D i p =
      ∑ T ∈ vertexTriangles D i, ∑ a ∈ triangleIncidences S T, incidenceAngle a.1 a.2 p := by
  rw [SimpleGraph.incidenceFinset_eq_filter, Finset.sum_filter]
  simp_rw [edgeAngleSum, Finset.ite_sum_zero]
  rw [sum_edgeOppositeSites D (fun e z => if i ∈ e then incidenceAngle e z p else 0),
    vertexAngleSum_eq_sum_triangles, ← Finset.sum_add_distrib, vertexTriangles, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T ht => ?_
  rw [triangleAngleAt, ← Finset.sum_add_distrib, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun _ ha => split_incidence ht i ha _

theorem sum_incidenceFinset_edgeAngleSum_of_injective (D : DelaunayTriangulation S)
    (i : S) (hp : Function.Injective p) :
    ∑ e ∈ D.graph.incidenceFinset i, edgeAngleSum D e p =
      (vertexTriangles D i).card * π - vertexAngleSum D i p := by
  rw [eq_sub_iff_add_eq, sum_incidenceFinset_edgeAngleSum_add_vertexAngleSum,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ ht => sum_incidenceAngle (mem_vertexTriangles.mp ht).1 hp

variable (D : DelaunayTriangulation S)

theorem sum_vertexAngleSum :
    ∑ i, vertexAngleSum D i Subtype.val = D.triangles.card * π :=
  sum_vertexAngleSum_of_injective D Subtype.val_injective

theorem sum_incidenceFinset_edgeAngleSum (i : S) :
    ∑ e ∈ D.graph.incidenceFinset i, edgeAngleSum D e Subtype.val =
      (vertexTriangles D i).card * π - vertexAngleSum D i Subtype.val :=
  sum_incidenceFinset_edgeAngleSum_of_injective D i Subtype.val_injective

private theorem eventually_injective_sites (S : Finset Pt) :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), Function.Injective p :=
  (eventually_forcedGraph_le Subtype.val_injective).mono fun _ hp => hp.1

theorem eventually_sum_vertexAngleSum :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), ∑ i, vertexAngleSum D i p = D.triangles.card * π :=
  (eventually_injective_sites S).mono fun _ hp => sum_vertexAngleSum_of_injective D hp

theorem eventually_sum_edgeAngleSum :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt),
      ∑ e ∈ D.graph.edgeFinset, edgeAngleSum D e p = D.triangles.card * π :=
  (eventually_injective_sites S).mono fun _ hp => sum_edgeAngleSum_of_injective D hp

theorem eventually_sum_incidenceFinset_edgeAngleSum :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), ∀ i : S,
      ∑ e ∈ D.graph.incidenceFinset i, edgeAngleSum D e p =
        (vertexTriangles D i).card * π - vertexAngleSum D i p :=
  (eventually_injective_sites S).mono fun _ hp i =>
    sum_incidenceFinset_edgeAngleSum_of_injective D i hp

theorem hasFDerivAt_sum_edgeAngleSum (E : Finset (Sym2 S)) :
    HasFDerivAt (fun p => ∑ e ∈ E, edgeAngleSum D e p)
      (∑ e ∈ E, edgeAngleRate D e) Subtype.val := by
  refine HasFDerivAt.fun_sum (A := edgeAngleSum D) fun e _ => ?_
  induction e using Sym2.inductionOn with
  | mk u v => exact hasFDerivAt_oppositeAngleSum D u v

theorem sum_edgeAngleRate_eq_zero :
    ∑ e ∈ D.graph.edgeFinset, edgeAngleRate D e = 0 :=
  (hasFDerivAt_sum_edgeAngleSum D D.graph.edgeFinset).unique
    ((hasFDerivAt_const (D.triangles.card * π) _).congr_of_eventuallyEq
      (eventually_sum_edgeAngleSum D))

theorem hasFDerivAt_vertexAngleSum (i : S) :
    HasFDerivAt (vertexAngleSum D i)
      (-(∑ e ∈ D.graph.incidenceFinset i, edgeAngleRate D e)) Subtype.val := by
  apply ((hasFDerivAt_sum_edgeAngleSum D (D.graph.incidenceFinset i)).const_sub
    ((vertexTriangles D i).card * π)).congr_of_eventuallyEq
  filter_upwards [eventually_sum_incidenceFinset_edgeAngleSum D] with p hp
  rw [hp i, sub_sub_cancel]

theorem sum_incidenceFinset_edgeAngleRate_eq_zero_of_eventuallyEq (i : S) {c : ℝ}
    (h : ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), vertexAngleSum D i p = c) :
    ∑ e ∈ D.graph.incidenceFinset i, edgeAngleRate D e = 0 :=
  neg_eq_zero.mp ((hasFDerivAt_vertexAngleSum D i).unique
    ((hasFDerivAt_const c _).congr_of_eventuallyEq h))

end DelaunayDirect.GPMotion
