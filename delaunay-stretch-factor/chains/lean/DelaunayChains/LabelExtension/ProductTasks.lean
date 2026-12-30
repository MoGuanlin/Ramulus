module

public import DelaunayChains.LabelExtension.ProductBisection
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace DelaunayChains.LabelExtension

abbrev BoundaryCurve := Option (Fin 4) × Fin 3

abbrev FamilyProduct (n : ℕ) :=
  {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2} ⊕ (Fin 3 × Fin n × Fin 3) ⊕ Fin 3

abbrev BoundaryProduct := FamilyProduct 4 ⊕ FamilyProduct 3 ⊕ BoundaryCurve

theorem boundaryProduct_counts :
    Fintype.card (FamilyProduct 4) = 45 ∧ Fintype.card (FamilyProduct 3) = 36 ∧
      Fintype.card BoundaryCurve = 15 ∧ Fintype.card BoundaryProduct = 96 := by
  have h : Fintype.card {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2} = 6 := by decide
  simp [BoundaryProduct, BoundaryCurve, FamilyProduct, h]

inductive ProductPartner where
  | curve (c : BoundaryCurve)
  | tail
  | rays
  deriving DecidableEq

def ProductPartner.varies : ProductPartner → Bool
  | .curve _ => true
  | .tail | .rays => false

structure ProductDomain where
  first : BoundaryCurve
  second : ProductPartner
  deriving DecidableEq

namespace BoundaryProduct

def domain : BoundaryProduct → ProductDomain
  | .inl (.inl ij) => ⟨(none, ij.val.1), .curve (none, ij.val.2)⟩
  | .inl (.inr (.inl (i, l, j))) => ⟨(none, i), .curve (some l, j)⟩
  | .inl (.inr (.inr i)) => ⟨(none, i), .tail⟩
  | .inr (.inl (.inl ij)) => ⟨(some 0, ij.val.1), .curve (some 0, ij.val.2)⟩
  | .inr (.inl (.inr (.inl (i, l, j)))) => ⟨(some 0, i), .curve (some l.succ, j)⟩
  | .inr (.inl (.inr (.inr i))) => ⟨(some 0, i), .tail⟩
  | .inr (.inr c) => ⟨c, .rays⟩

theorem domain_injective : Function.Injective domain := by
  have hn (l : Fin 3) : (0 : Fin 4) ≠ l.succ := (Fin.succ_ne_zero l).symm
  intro p q h
  rcases p with (⟨⟨i, j⟩, _⟩ | ⟨i, l, j⟩ | i) | (⟨⟨i, j⟩, _⟩ | ⟨i, l, j⟩ | i) | c <;>
    rcases q with (⟨⟨u, v⟩, _⟩ | ⟨u, k, v⟩ | u) | (⟨⟨u, v⟩, _⟩ | ⟨u, k, v⟩ | u) | d <;>
    simp [domain, hn] at h ⊢ <;> exact h

theorem card_domains : (Finset.univ.image domain).card = 96 := by
  rw [Finset.card_image_of_injective _ domain_injective, Finset.card_univ]
  exact boundaryProduct_counts.2.2.2

end BoundaryProduct

abbrev ProductTrees (α : Type*) := (p : BoundaryProduct) → ProductTree α p.domain.second.varies

variable {α : Type*}

namespace ProductTrees

theorem length_leaves (trees : ProductTrees α) :
    (∑ p, ((trees p).leaves .unit .unit).length) = (∑ p, (trees p).splits) + 96 := by
  simp [ProductTree.length_leaves, Finset.sum_add_distrib, boundaryProduct_counts.2.2.2]

def Passes (trees : ProductTrees α)
    (pass : ProductDomain → α → ParamInterval → ParamInterval → Prop) : Prop :=
  ∀ p a I J, (a, I, J) ∈ (trees p).leaves .unit .unit → pass p.domain a I J

end ProductTrees

end DelaunayChains.LabelExtension
