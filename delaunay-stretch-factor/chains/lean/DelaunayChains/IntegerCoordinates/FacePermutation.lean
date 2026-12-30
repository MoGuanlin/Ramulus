import DelaunayChains.IntegerCoordinates.OrientedEdges

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Equiv

def dartReversal {V : Type*} (G : SimpleGraph V) : Perm G.Dart :=
  SimpleGraph.Dart.symm_involutive.toPerm _

@[simp] theorem dartReversal_apply {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    dartReversal G d = d.symm := rfl

theorem dartReversal_involutive {V : Type*} (G : SimpleGraph V) :
    Function.Involutive (dartReversal G) := SimpleGraph.Dart.symm_involutive

theorem dartReversal_ne {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    dartReversal G d ≠ d := d.symm_ne

theorem eq_of_sameCycle {A B : Type*} [Finite A] {σ : Perm A} {g : A → B}
    (hg : ∀ d, g (σ d) = g d) {d e : A} (h : σ.SameCycle d e) : g d = g e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, hg, ← ih]

theorem sameCycle_dartReversal_iff {V : Type*} [Finite V] (G : SimpleGraph V) (d e : G.Dart) :
    (dartReversal G).SameCycle d e ↔ d.edge = e.edge := by
  refine ⟨eq_of_sameCycle (g := SimpleGraph.Dart.edge) SimpleGraph.Dart.edge_symm, fun he => ?_⟩
  rcases (SimpleGraph.dart_edge_eq_iff d e).mp he with h | h
  · exact h.sameCycle _
  rw [h]
  exact (Perm.SameCycle.refl (dartReversal G) e).apply_left

variable {X : Finset Pt} {DX : DelaunayTriangulation X}
  {a b c : Option X} {f : Triangle ⊕ Sym2 X}

def OrientedFace.dart (h : OrientedFace DX f a b c) : (exteriorGraph DX).Dart :=
  ⟨(a, b), h.adj⟩

variable (DX)

def faceStep (d : (exteriorGraph DX).Dart) : (exteriorGraph DX).Dart :=
  let hc := (existsUnique_oriented_third DX d.adj).exists
  ⟨(d.snd, hc.choose), hc.choose_spec.choose_spec.cyclic.adj⟩

theorem orientedFace_faceStep (d : (exteriorGraph DX).Dart) :
    ∃ f, OrientedFace DX f d.fst d.snd (faceStep DX d).snd :=
  (existsUnique_oriented_third DX d.adj).exists.choose_spec

variable {DX} in
theorem OrientedFace.faceStep_eq (h : OrientedFace DX f a b c) :
    faceStep DX h.dart = h.cyclic.dart := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl ((existsUnique_oriented_third DX h.adj).unique
    (orientedFace_faceStep DX h.dart) ⟨f, h⟩)

theorem faceStep_three (d : (exteriorGraph DX).Dart) :
    faceStep DX (faceStep DX (faceStep DX d)) = d := by
  obtain ⟨_, h⟩ := orientedFace_faceStep DX d
  change faceStep DX (faceStep DX (faceStep DX h.dart)) = h.dart
  rw [h.faceStep_eq, h.cyclic.faceStep_eq, h.cyclic.cyclic.faceStep_eq]

def facePerm : Perm (exteriorGraph DX).Dart where
  toFun := faceStep DX
  invFun d := faceStep DX (faceStep DX d)
  left_inv := faceStep_three DX
  right_inv := faceStep_three DX

@[simp] theorem facePerm_fst (d : (exteriorGraph DX).Dart) :
    (facePerm DX d).fst = d.snd := rfl

variable {DX} in
theorem OrientedFace.facePerm_eq (h : OrientedFace DX f a b c) :
    facePerm DX h.dart = h.cyclic.dart := h.faceStep_eq

theorem facePerm_cube : facePerm DX ^ 3 = 1 := by
  apply Equiv.ext
  intro d
  rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply]
  exact faceStep_three DX d

theorem facePerm_ne (d : (exteriorGraph DX).Dart) : facePerm DX d ≠ d :=
  fun hd => d.snd_ne_fst (congrArg (·.fst) hd)

theorem minimalPeriod_facePerm (d : (exteriorGraph DX).Dart) :
    Function.minimalPeriod (facePerm DX) d = 3 :=
  Function.minimalPeriod_eq_prime (faceStep_three DX d) (facePerm_ne DX d)

def exteriorRotation : Perm (exteriorGraph DX).Dart :=
  facePerm DX * dartReversal (exteriorGraph DX)

theorem exteriorRotation_apply (d : (exteriorGraph DX).Dart) :
    exteriorRotation DX d = facePerm DX d.symm := rfl

variable {DX} in
theorem OrientedFace.rotation_eq (h : OrientedFace DX f a b c) :
    exteriorRotation DX h.dart.symm = h.cyclic.dart := by
  rw [exteriorRotation_apply, SimpleGraph.Dart.symm_symm, h.facePerm_eq]

@[simp] theorem exteriorRotation_fst (d : (exteriorGraph DX).Dart) :
    (exteriorRotation DX d).fst = d.fst := rfl

theorem fst_eq_of_sameCycle_rotation {d e : (exteriorGraph DX).Dart}
    (h : (exteriorRotation DX).SameCycle d e) : d.fst = e.fst :=
  eq_of_sameCycle (g := fun d : (exteriorGraph DX).Dart => d.fst) (exteriorRotation_fst DX) h

theorem exteriorRotation_mul_reversal :
    exteriorRotation DX * dartReversal (exteriorGraph DX) = facePerm DX := by
  apply Equiv.ext
  intro d
  rw [Perm.mul_apply, dartReversal_apply, exteriorRotation_apply, SimpleGraph.Dart.symm_symm]

end DelaunayChains.IntegerCoordinates
