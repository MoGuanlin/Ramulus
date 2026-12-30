import DelaunayChains.IntegerCoordinates.FacePermutation

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Equiv Finset
open scoped Classical

def cycleCount {A : Type*} (σ : Perm A) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid σ))

def cycleEquivOfSurjective {A B : Type*} (σ : Perm A) (g : A → B)
    (hs : Function.Surjective g) (he : ∀ d e, σ.SameCycle d e ↔ g d = g e) :
    Quotient (Perm.SameCycle.setoid σ) ≃ B :=
  (Quotient.congrRight (r' := Setoid.ker g) he).trans (Setoid.quotientKerEquivOfSurjective g hs)

@[simp] theorem cycleCount_one {A : Type*} : cycleCount (1 : Perm A) = Nat.card A :=
  Nat.card_congr (cycleEquivOfSurjective 1 id Function.surjective_id
    (fun _ _ => Perm.sameCycle_one))

variable {X : Finset Pt} (DX : DelaunayTriangulation X)
  {a b c : Option X} {f : Triangle ⊕ Sym2 X}

def dartFace (d : (exteriorGraph DX).Dart) : exteriorFaces DX :=
  let hf := orientedFace_faceStep DX d
  ⟨hf.choose, (mem_filter.mp hf.choose_spec.incidence).1⟩

theorem orientedFace_dartFace (d : (exteriorGraph DX).Dart) :
    OrientedFace DX (dartFace DX d).val d.fst d.snd (facePerm DX d).snd :=
  (orientedFace_faceStep DX d).choose_spec

variable {DX} in
theorem OrientedFace.dartFace_eq (h : OrientedFace DX f a b c) :
    (dartFace DX h.dart).val = f :=
  (existsUnique_orientedFace DX h.adj).unique ⟨_, orientedFace_dartFace DX h.dart⟩ ⟨c, h⟩

theorem dartFace_surjective : Function.Surjective (dartFace DX) := by
  intro f
  obtain ⟨_, _, _, h⟩ := exists_orientedFace DX f.property
  exact ⟨h.dart, Subtype.ext h.dartFace_eq⟩

@[simp] theorem dartFace_facePerm (d : (exteriorGraph DX).Dart) :
    dartFace DX (facePerm DX d) = dartFace DX d := by
  have h := orientedFace_dartFace DX d
  apply Subtype.ext
  change (dartFace DX (facePerm DX h.dart)).val = _
  rw [h.facePerm_eq]
  exact h.cyclic.dartFace_eq

namespace OrientedFace
variable {DX} {u v w : Option X}

theorem dart_eq_of_same_tail (h : OrientedFace DX f a b c) (k : OrientedFace DX f a v w) :
    h.dart = k.dart := by
  have hv := (mem_filter.mp k.incidence).2.2
  rw [h.vertices, mem_insert, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact (k.ne rfl).elim
  · rfl
  exact (h.cyclic.cyclic.not_reverse k).elim

theorem sameCycle (h : OrientedFace DX f a b c) (k : OrientedFace DX f u v w) :
    (facePerm DX).SameCycle h.dart k.dart := by
  have hu := (mem_filter.mp k.incidence).2.1
  rw [h.vertices, mem_insert, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact (h.dart_eq_of_same_tail k).sameCycle _
  · rw [← h.cyclic.dart_eq_of_same_tail k, ← h.facePerm_eq]
    exact (Perm.SameCycle.refl _ _).apply_right
  rw [← h.cyclic.cyclic.dart_eq_of_same_tail k, ← h.cyclic.facePerm_eq, ← h.facePerm_eq]
  exact (Perm.SameCycle.refl _ _).apply_right.apply_right

end OrientedFace

theorem sameCycle_facePerm_iff (d e : (exteriorGraph DX).Dart) :
    (facePerm DX).SameCycle d e ↔ dartFace DX d = dartFace DX e := by
  refine ⟨eq_of_sameCycle (dartFace_facePerm DX), fun he => ?_⟩
  have h := orientedFace_dartFace DX e
  rw [← he] at h
  exact (orientedFace_dartFace DX d).sameCycle h

theorem not_sameCycle_facePerm_symm (d : (exteriorGraph DX).Dart) :
    ¬ (facePerm DX).SameCycle d d.symm := by
  intro h
  have hr := orientedFace_dartFace DX d.symm
  rw [← (sameCycle_facePerm_iff DX _ _).mp h] at hr
  exact (orientedFace_dartFace DX d).not_reverse hr

def faceCycleEquiv : Quotient (Perm.SameCycle.setoid (facePerm DX)) ≃ exteriorFaces DX :=
  cycleEquivOfSurjective _ _ (dartFace_surjective DX) (sameCycle_facePerm_iff DX)

@[simp] theorem faceCycleEquiv_mk (d : (exteriorGraph DX).Dart) :
    faceCycleEquiv DX (Quotient.mk _ d) = dartFace DX d := rfl

theorem cycleCount_facePerm : cycleCount (facePerm DX) = (exteriorFaces DX).card := by
  rw [cycleCount, Nat.card_congr (faceCycleEquiv DX), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem cycleCount_exteriorRotation_mul_reversal :
    cycleCount (exteriorRotation DX * dartReversal (exteriorGraph DX)) = 2 * X.card - 2 := by
  rw [exteriorRotation_mul_reversal, cycleCount_facePerm, card_exteriorFaces]

theorem exterior_euler_cycles :
    Fintype.card (Option X) + cycleCount (exteriorRotation DX * dartReversal (exteriorGraph DX)) =
      (exteriorGraph DX).edgeFinset.card + 2 := by
  rw [exteriorRotation_mul_reversal, cycleCount_facePerm, exterior_euler]

theorem exterior_euler_darts :
    2 * (Nat.card (Option X) + cycleCount (exteriorRotation DX * dartReversal (exteriorGraph DX))) =
      Nat.card (exteriorGraph DX).Dart + 4 := by
  rw [Nat.card_eq_fintype_card, exterior_euler_cycles, Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges, mul_add]

end DelaunayChains.IntegerCoordinates
