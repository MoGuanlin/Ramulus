module

public import DelaunayDirect.LowerGP.TriangleCrossing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

theorem Hinge.sum_crossing_sides {ι : Type*} {J : Hinge ι}
    (he : J.after.edge = J.before.edge.swap) (s : ι → Site) (x v : Point) :
    (J.sides.map fun G => (G.map s).crossing x v).sum = 0 := by
  have hs : J.after.src = J.before.dst := congrArg Prod.fst he
  have hd : J.after.dst = J.before.src := congrArg Prod.snd he
  simp only [Hinge.sides, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_singleton, Face.crossing, Face.map, hs, hd]
  rw [RayCrossing.crossing_reverse, neg_add_cancel]

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S} {x v : Point}

def boundaryCrossing (D : RhombusSort S) (x v : Point) : ℤ :=
  (D.boundary.map fun G => (G.map D.site).crossing x v).sum

theorem boundaryCrossing_eq_sum_get (D : RhombusSort S) (x v : Point) :
    D.boundaryCrossing x v =
      ∑ i : Fin D.boundary.length, ((D.boundary.get i).map D.site).crossing x v :=
  (Fin.sum_univ_fun_getElem D.boundary (fun G => (G.map D.site).crossing x v)).symm

theorem mem_faceSides_of_mem_sides {F G : Face D.Vertex} (hf : F ∈ D.faces)
    (hg : G ∈ F.sides) : G ∈ D.faceSides :=
  Multiset.mem_bind.mpr ⟨F, Multiset.mem_coe.mpr hf, hg⟩

open scoped Classical

def faceOccurrences (D : RhombusSort S) (x : Point) : Finset (Fin D.faces.length) :=
  Finset.univ.filter fun i => x ∈ interior ((D.faces.get i).map D.site).hull

@[simp] theorem mem_faceOccurrences {i : Fin D.faces.length} :
    i ∈ D.faceOccurrences x ↔ x ∈ interior ((D.faces.get i).map D.site).hull := by
  simp [faceOccurrences]

namespace Built

variable (H : Built h k D)
include H

theorem sum_crossing_hinges (x v : Point) :
    (((D.hinges : Multiset (Hinge D.Vertex)).bind Hinge.sides).map
      fun G => (G.map D.site).crossing x v).sum = 0 := by
  rw [Multiset.map_bind, Multiset.sum_bind]
  apply Multiset.sum_eq_zero
  rw [Multiset.forall_mem_map_iff]
  intro J hj
  exact Hinge.sum_crossing_sides (H.ok.2.1 J (Multiset.mem_coe.mp hj)).1 D.site x v

theorem sum_crossing_faceSides (x v : Point) :
    (D.faceSides.map fun G => (G.map D.site).crossing x v).sum = D.boundaryCrossing x v := by
  rw [faceSides, H.partition, Multiset.map_add, Multiset.sum_add, H.sum_crossing_hinges,
    add_zero, Multiset.map_coe, Multiset.sum_coe]
  rfl

theorem mem_interior_face_iff
    (hoff : ∀ G ∈ D.faceSides, x ∉ segment ℝ (D.site G.src).point (D.site G.dst).point)
    {F : Face D.Vertex} (hf : F ∈ D.faces) :
    x ∈ interior (F.map D.site).hull ↔ x ∈ (F.map D.site).hull := by
  have off (G : Face D.Vertex) (hg : G ∈ F.sides) :=
    hoff G (mem_faceSides_of_mem_sides hf hg)
  exact mem_interior_triangle_iff_of_off (H.ok.1 F hf).1 (off F (by simp [Face.sides]))
    (off F.rot (by simp [Face.sides])) (off F.rot.rot (by simp [Face.sides]))

variable (hg : ∀ G ∈ D.faceSides,
  RayCrossing.Generic x v (D.site G.src).point (D.site G.dst).point)
include hg

theorem boundaryCrossing_eq_sum :
    D.boundaryCrossing x v = ∑ i : Fin D.faces.length,
      if x ∈ interior ((D.faces.get i).map D.site).hull then 1 else 0 := by
  rw [← H.sum_crossing_faceSides, faceSides, Multiset.map_bind, Multiset.sum_bind,
    Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem]
  apply Finset.sum_congr rfl
  intro i _
  have hf := D.faces.get_mem i
  exact Face.sum_crossing_sides (H.ok.1 _ hf).1
    (fun G hm => hg G (mem_faceSides_of_mem_sides hf hm))

theorem boundaryCrossing_eq_card :
    D.boundaryCrossing x v = ((D.faceOccurrences x).card : ℤ) := by
  rw [H.boundaryCrossing_eq_sum hg, Finset.sum_boole]
  rfl

theorem boundaryCrossing_eq_of_generic {w : Point}
    (hw : ∀ G ∈ D.faceSides, RayCrossing.Generic x w (D.site G.src).point (D.site G.dst).point) :
    D.boundaryCrossing x v = D.boundaryCrossing x w := by
  rw [H.boundaryCrossing_eq_card hg, H.boundaryCrossing_eq_card hw]

theorem boundaryCrossing_eq_zero_iff :
    D.boundaryCrossing x v = 0 ↔
      ∀ i : Fin D.faces.length, x ∉ interior ((D.faces.get i).map D.site).hull := by
  rw [H.boundaryCrossing_eq_card hg, Nat.cast_eq_zero, faceOccurrences,
    Finset.card_filter_eq_zero_iff]
  simp

theorem boundaryCrossing_eq_one_iff :
    D.boundaryCrossing x v = 1 ↔
      ∃! i : Fin D.faces.length, x ∈ interior ((D.faces.get i).map D.site).hull := by
  rw [H.boundaryCrossing_eq_card hg, Nat.cast_eq_one, Finset.card_eq_one_iff_existsUnique]
  simp only [mem_faceOccurrences]

end Built

end RhombusSort

end DelaunayDirect.LowerGP
