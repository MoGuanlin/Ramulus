module

public import DelaunayChains.LabelExtension.ProductTasks

@[expose] public section

namespace DelaunayChains.LabelExtension

namespace BoundaryCurve

def NextFamily : Option (Fin 4) → Option (Fin 4) → Prop
  | _, none => False
  | none, some j => j = 0
  | some i, some j => j.val = i.val + 1

instance : (i j : Option (Fin 4)) → Decidable (NextFamily i j)
  | _, none => isFalse id
  | none, some j => inferInstanceAs (Decidable (j = 0))
  | some i, some j => inferInstanceAs (Decidable (j.val = i.val + 1))

def Follows (a b : BoundaryCurve) : Prop :=
  (a.1 = b.1 ∧ a.2 = 0 ∧ b.2 = 1) ∨
    (NextFamily a.1 b.1 ∧ ((a.2 = 1 ∧ b.2 = 2) ∨ (a.2 = 2 ∧ b.2 = 0)))

instance (a b : BoundaryCurve) : Decidable (Follows a b) := by
  unfold Follows
  infer_instance

end BoundaryCurve

inductive ProductLeaf where
  | ball (a : ℕ) (other : Option ℕ)
  | diagonal (dir : ℤ × ℤ)
  | join (reverse : Bool) (dir : ℤ × ℤ)
  | axial
  deriving DecidableEq

inductive ProductMargin where
  | radius (c : BoundaryCurve) (I : ParamInterval) (a : ℕ)
  | curves (c : BoundaryCurve) (I : ParamInterval) (a : ℕ)
      (c' : BoundaryCurve) (J : ParamInterval) (b : ℕ)
  | tail (c : BoundaryCurve) (I : ParamInterval) (a : ℕ)
  | rays (c : BoundaryCurve) (I : ParamInterval) (a : ℕ)
  | projection (c : BoundaryCurve) (l r : ℚ) (dir : ℤ × ℤ)
  deriving DecidableEq

namespace ProductLeaf

def horizontal : ℤ × ℤ := (10 ^ 42, 0)

def joinRequests (c c' : BoundaryCurve) (l v : ℚ) (dir : ℤ × ℤ) :
    Option (List ProductMargin) :=
  if c.Follows c' then some [.projection c l 1 dir, .projection c' 0 v dir] else none

def requests (a : ProductLeaf) (D : ProductDomain) (I J : ParamInterval) :
    Option (List ProductMargin) :=
  match a, D.second with
  | .ball r (some s), .curve b =>
      some [.radius D.first I r, .radius b J s, .curves D.first I r b J s]
  | .ball r none, .tail => some [.radius D.first I r, .tail D.first I r]
  | .ball r none, .rays => some [.radius D.first I r, .rays D.first I r]
  | .diagonal dir, .curve b =>
      if D.first = b then
        some [.projection D.first (min I.lo J.lo) (max I.hi J.hi) dir]
      else none
  | .join false dir, .curve b => joinRequests D.first b I.lo J.hi dir
  | .join true dir, .curve b => joinRequests b D.first J.lo I.hi dir
  | .axial, .rays =>
      if I.lo = 0 ∧ (D.first = (none, 0) ∨ D.first = (none, 2)) then
        some [.projection D.first 0 I.hi horizontal]
      else none
  | _, _ => none

def Passes (ok : ProductMargin → Prop) (D : ProductDomain) (a : ProductLeaf)
    (I J : ParamInterval) : Prop :=
  ∃ ms, a.requests D I J = some ms ∧ ∀ m ∈ ms, ok m

end ProductLeaf

namespace ProductTrees

variable (trees : ProductTrees ProductLeaf)

def validAt (p : BoundaryProduct) : Bool :=
  ((trees p).leaves .unit .unit).all fun (a, I, J) => (a.requests p.domain I J).isSome

def margins (p : BoundaryProduct) : List ProductMargin :=
  ((trees p).leaves .unit .unit).flatMap fun (a, I, J) => (a.requests p.domain I J).getD []

theorem passes_iff (ok : ProductMargin → Prop) :
    trees.Passes (ProductLeaf.Passes ok) ↔
      (∀ p, trees.validAt p = true) ∧ ∀ p, ∀ m ∈ trees.margins p, ok m := by
  constructor
  · intro h
    constructor
    · intro p
      apply List.all_eq_true.mpr
      rintro ⟨a, I, J⟩ ha
      obtain ⟨ms, hm, _⟩ := h p a I J ha
      exact Option.isSome_iff_exists.mpr ⟨ms, hm⟩
    · intro p m hm
      obtain ⟨⟨a, I, J⟩, ha, hmem⟩ := List.mem_flatMap.mp hm
      obtain ⟨ms, he, hok⟩ := h p a I J ha
      exact hok m (by simpa only [he, Option.getD_some] using hmem)
  · rintro ⟨hv, hm⟩ p a I J ha
    obtain ⟨ms, he⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (hv p) (a, I, J) ha)
    refine ⟨ms, he, fun m hmem => hm p m (List.mem_flatMap.mpr ⟨(a, I, J), ha, ?_⟩)⟩
    simpa only [he, Option.getD_some] using hmem

end ProductTrees
end DelaunayChains.LabelExtension
