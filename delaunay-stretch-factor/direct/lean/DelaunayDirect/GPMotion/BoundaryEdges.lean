module

public import DelaunayDirect.GPMotion.BoundaryAngles
import Mathlib.Geometry.Euclidean.Triangle

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry
open scoped Classical Real CoordinatePlane

variable {S : Finset Pt} {D : DelaunayTriangulation S} {i j : S} {p : S × S} {z : Pt}

def boundarySites (S : Finset Pt) : Finset S :=
  Finset.univ.filter fun i : S => i.val ∉ interior (convexHull ℝ (S : Set Pt))

@[simp] theorem mem_boundarySites :
    i ∈ boundarySites S ↔ i.val ∉ interior (convexHull ℝ (S : Set Pt)) := by
  simp [boundarySites]

def orientedBoundaryEdges (D : DelaunayTriangulation S) : Finset (S × S) :=
  Finset.univ.filter fun p : S × S => p.2 ∈ boundaryRays D p.1 1

@[simp] theorem mem_orientedBoundaryEdges :
    p ∈ orientedBoundaryEdges D ↔ p.2 ∈ boundaryRays D p.1 1 := by
  simp [orientedBoundaryEdges]

theorem mem_orientedBoundaryEdges_iff_final :
    p ∈ orientedBoundaryEdges D ↔ p.1 ∈ boundaryRays D p.2 (-1) := by
  rw [mem_orientedBoundaryEdges]
  exact ⟨reverse_mem_boundaryRays, fun h => by
    simpa only [neg_neg] using reverse_mem_boundaryRays h⟩

theorem swap_notMem_orientedBoundaryEdges (hp : p ∈ orientedBoundaryEdges D) :
    p.swap ∉ orientedBoundaryEdges D := by
  intro h
  exact (Finset.mem_sdiff.mp (mem_orientedBoundaryEdges.mp hp)).2
    (Finset.mem_sdiff.mp (mem_orientedBoundaryEdges_iff_final.mp h)).1

theorem bijOn_fst_orientedBoundaryEdges (D : DelaunayTriangulation S) :
    Set.BijOn Prod.fst (orientedBoundaryEdges D : Set (S × S)) (boundarySites S) := by
  refine ⟨fun _ hp => mem_boundarySites.mpr
    (notMem_interior_of_mem_boundaryRays (mem_orientedBoundaryEdges.mp hp)), ?_, ?_⟩
  · rintro ⟨i, j⟩ hp ⟨k, l⟩ hq (he : i = k)
    subst k
    exact Prod.ext rfl (eq_of_mem_boundaryRays (mem_orientedBoundaryEdges.mp hp)
      (mem_orientedBoundaryEdges.mp hq))
  · intro i hi
    obtain ⟨j, hj⟩ := nonempty_boundaryRays D (mem_boundarySites.mp hi) one_ne_zero
    exact ⟨(i, j), mem_orientedBoundaryEdges.mpr hj, rfl⟩

theorem bijOn_snd_orientedBoundaryEdges (D : DelaunayTriangulation S) :
    Set.BijOn Prod.snd (orientedBoundaryEdges D : Set (S × S)) (boundarySites S) := by
  refine ⟨fun _ hp => mem_boundarySites.mpr
    (notMem_interior_of_mem_boundaryRays (mem_orientedBoundaryEdges_iff_final.mp hp)), ?_, ?_⟩
  · rintro ⟨i, j⟩ hp ⟨k, l⟩ hq (he : j = l)
    subst l
    exact Prod.ext (eq_of_mem_boundaryRays (mem_orientedBoundaryEdges_iff_final.mp hp)
      (mem_orientedBoundaryEdges_iff_final.mp hq)) rfl
  · intro j hj
    obtain ⟨i, hi⟩ := nonempty_boundaryRays D (mem_boundarySites.mp hj)
      (by decide : (-1 : SignType) ≠ 0)
    exact ⟨(i, j), mem_orientedBoundaryEdges_iff_final.mpr hi, rfl⟩

theorem card_orientedBoundaryEdges (D : DelaunayTriangulation S) :
    (orientedBoundaryEdges D).card = (boundarySites S).card :=
  (bijOn_fst_orientedBoundaryEdges D).finsetCard_eq _

def boundaryEdges (D : DelaunayTriangulation S) : Finset (Sym2 S) :=
  D.graph.edgeFinset.filter fun e => (edgeOppositeSites D e).card = 1

theorem mem_boundaryEdges {e : Sym2 S} :
    e ∈ boundaryEdges D ↔ e ∈ D.graph.edgeFinset ∧ (edgeOppositeSites D e).card = 1 :=
  Finset.mem_filter

theorem mem_boundaryEdges_mk :
    s(i, j) ∈ boundaryEdges D ↔
      (i, j) ∈ orientedBoundaryEdges D ∨ (j, i) ∈ orientedBoundaryEdges D := by
  rw [mem_boundaryEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    mem_orientedBoundaryEdges, mem_orientedBoundaryEdges_iff_final]
  change _ ↔ j ∈ boundaryRays D i 1 ∨ j ∈ boundaryRays D i (-1)
  rw [← Finset.mem_union, mem_union_boundaryRays]
  refine and_congr_right fun h => ?_
  rw [card_edgeOppositeSites D h]
  split <;> simp [*]

theorem bijOn_mk_orientedBoundaryEdges (D : DelaunayTriangulation S) :
    Set.BijOn Sym2.mk.uncurry (orientedBoundaryEdges D : Set (S × S)) (boundaryEdges D) := by
  refine ⟨fun _ hp => mem_boundaryEdges_mk.mpr (Or.inl hp), ?_, ?_⟩
  · intro p hp q hq he
    exact (Sym2.mk_eq_mk_iff.mp he).resolve_right fun h =>
      swap_notMem_orientedBoundaryEdges hq (h ▸ hp)
  · intro e he
    induction e using Sym2.inductionOn with
    | mk i j =>
      rcases mem_boundaryEdges_mk.mp he with h | h
      · exact ⟨(i, j), h, rfl⟩
      · exact ⟨(j, i), h, Sym2.eq_swap⟩

theorem card_boundaryEdges (D : DelaunayTriangulation S) :
    (boundaryEdges D).card = (boundarySites S).card :=
  ((bijOn_mk_orientedBoundaryEdges D).finsetCard_eq _).symm.trans (card_orientedBoundaryEdges D)

theorem sum_orientedBoundaryEdges_fst {M : Type*} [AddCommMonoid M]
    (D : DelaunayTriangulation S) (f : S → M) :
    ∑ p ∈ orientedBoundaryEdges D, f p.1 = ∑ i ∈ boundarySites S, f i := by
  have h := bijOn_fst_orientedBoundaryEdges D
  exact Finset.sum_nbij Prod.fst (fun _ hp => h.mapsTo hp) h.injOn h.surjOn fun _ _ => rfl

theorem sum_orientedBoundaryEdges_snd {M : Type*} [AddCommMonoid M]
    (D : DelaunayTriangulation S) (f : S → M) :
    ∑ p ∈ orientedBoundaryEdges D, f p.2 = ∑ i ∈ boundarySites S, f i := by
  have h := bijOn_snd_orientedBoundaryEdges D
  exact Finset.sum_nbij Prod.snd (fun _ hp => h.mapsTo hp) h.injOn h.surjOn fun _ _ => rfl

theorem sum_vertexAngleSum_eq_sum_baseAngles (D : DelaunayTriangulation S)
    (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∑ i ∈ boundarySites S, vertexAngleSum D i Subtype.val =
      ∑ p ∈ orientedBoundaryEdges D, (∠ p.2.val p.1.val z + ∠ z p.2.val p.1.val) := by
  let f (s : SignType) (i : S) := ∑ j ∈ boundaryRays D i s, ∠ j.val i.val z
  calc
    _ = ∑ i ∈ boundarySites S, (f 1 i + f (-1) i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨u, hu⟩ := nonempty_boundaryRays D (mem_boundarySites.mp hi) one_ne_zero
      obtain ⟨v, hv⟩ := nonempty_boundaryRays D (mem_boundarySites.mp hi)
        (by decide : (-1 : SignType) ≠ 0)
      rw [vertexAngleSum_eq_add_of_boundaryRays hu hv hz, angle_comm z]
      simp only [f, boundaryRays_eq_singleton hu, boundaryRays_eq_singleton hv, Finset.sum_singleton]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← sum_orientedBoundaryEdges_fst D (f 1),
        ← sum_orientedBoundaryEdges_snd D (f (-1)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [angle_comm z]
      simp only [f, boundaryRays_eq_singleton (mem_orientedBoundaryEdges.mp hp),
        boundaryRays_eq_singleton (mem_orientedBoundaryEdges_iff_final.mp hp), Finset.sum_singleton]

theorem sum_boundaryAngles_add_sum_centralAngles (D : DelaunayTriangulation S)
    (hz : z ∈ interior (convexHull ℝ (S : Set Pt))) :
    (∑ i ∈ boundarySites S, vertexAngleSum D i Subtype.val) +
      (∑ p ∈ orientedBoundaryEdges D, ∠ p.1.val z p.2.val) = (boundarySites S).card * π := by
  rw [sum_vertexAngleSum_eq_sum_baseAngles D hz, ← Finset.sum_add_distrib,
    ← card_orientedBoundaryEdges D, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [add_right_comm]
  exact angle_add_angle_add_angle_eq_pi z
    (Subtype.val_injective.ne (adj_of_mem_boundaryRays (mem_orientedBoundaryEdges.mp hp)).ne)

end DelaunayDirect.GPMotion
