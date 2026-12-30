module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPathVectors
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Choose

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Module

variable {n m : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ)

theorem affineSpan_shortestPathVectors_ne_bot :
    affineSpan ℝ (B.shortestPathVectors p) ≠ ⊥ :=
  (AffineSubspace.nonempty_iff_ne_bot _).mp ((B.shortestPathVectors_nonempty p).affineSpan ℝ)

structure IsShortestPathBasis (P : Fin m → B.H.Path B.source B.target) : Prop where
  shortest (i : Fin m) : B.walkLength p (P i).val = B.terminalDistance p
  independent : AffineIndependent ℝ (fun i => B.pathVector (P i))
  span_eq : affineSpan ℝ (Set.range fun i => B.pathVector (P i)) =
    affineSpan ℝ (B.shortestPathVectors p)

theorem exists_shortestPathBasis :
    ∃ (m : ℕ) (P : Fin m → B.H.Path B.source B.target), B.IsShortestPathBasis p P := by
  obtain ⟨s, hs, hspan, hi⟩ :=
    exists_affineIndependent ℝ (B.H.edgeSet → ℝ) (B.shortestPathVectors p)
  have : Finite s := ((B.shortestPathVectors_finite p).subset hs).to_subtype
  let e := (Finite.equivFin s).symm
  choose P hP hv using fun i => (B.mem_shortestPathVectors_iff p _).mp (hs (e i).property)
  have he : (fun i => B.pathVector (P i)) = Subtype.val ∘ e := funext hv
  refine ⟨_, P, hP, ?_, ?_⟩
  · rw [he]
    exact (affineIndependent_equiv e).mpr hi
  · rw [he, e.surjective.range_comp, Subtype.range_coe, hspan]

namespace IsShortestPathBasis

variable {B : BoundaryLists n} {p : B.Vertex → ℂ}
  {P : Fin m → B.H.Path B.source B.target} (h : B.IsShortestPathBasis p P)

include h

theorem one_le : 1 ≤ m := by
  have hn := (B.shortestPathVectors_nonempty p).affineSpan ℝ
  rw [← h.span_eq, affineSpan_nonempty, Set.range_nonempty_iff_nonempty] at hn
  obtain ⟨i⟩ := hn
  exact (Nat.zero_le i.val).trans_lt i.isLt

theorem card_eq :
    m = finrank ℝ (affineSpan ℝ (B.shortestPathVectors p)).direction + 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, h.one_le⟩⟩
  rw [← h.span_eq, direction_affineSpan, h.independent.finrank_vectorSpan_add_one,
    Fintype.card_fin]

variable {E A : Type*} [AddCommGroup E] [Module ℝ E] [AddTorsor E A]

theorem eqOn_affineSpan (F G : (B.H.edgeSet → ℝ) →ᵃ[ℝ] A)
    (he : ∀ i, F (B.pathVector (P i)) = G (B.pathVector (P i))) :
    Set.EqOn F G (affineSpan ℝ (B.shortestPathVectors p)) := by
  rw [← h.span_eq]
  apply AffineMap.eqOn_affineSpan
  rintro _ ⟨i, rfl⟩
  exact he i

theorem eq_of_mem (F : (B.H.edgeSet → ℝ) →ᵃ[ℝ] A) {a : A}
    (he : ∀ i, F (B.pathVector (P i)) = a)
    {f : B.H.edgeSet → ℝ} (hf : f ∈ B.shortestPathVectors p) : F f = a :=
  h.eqOn_affineSpan F (AffineMap.const ℝ _ a) he (mem_affineSpan ℝ hf)

end IsShortestPathBasis

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem affineSpan_shortestPathVectors_le_unitFlows :
    affineSpan ℝ (D.boundary.shortestPathVectors D.develop) ≤ D.boundary.unitFlows D.develop :=
  affineSpan_le_of_subset_coe D.shortestPathVectors_subset_unitFlows

theorem exists_shortestPathBasis_of_lt
    (hlt : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) <
      D.boundary.unitFlows D.develop) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n + 1 ∧
      ∃ P : Fin m → D.boundary.H.Path D.boundary.source D.boundary.target,
        D.boundary.IsShortestPathBasis D.develop P := by
  have hd := AffineSubspace.finDim_strictMono hlt
  rw [AffineSubspace.finDim_eq_finrank (D.boundary.affineSpan_shortestPathVectors_ne_bot D.develop),
    D.finDim_unitFlows, Nat.cast_lt] at hd
  obtain ⟨m, P, hP⟩ := D.boundary.exists_shortestPathBasis D.develop
  exact ⟨m, hP.one_le, hP.card_eq.trans_le hd, P, hP⟩

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
