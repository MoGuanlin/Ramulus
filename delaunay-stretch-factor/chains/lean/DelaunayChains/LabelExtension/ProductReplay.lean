module

public import DelaunayChains.LabelExtension.ProductReplayData

@[expose] public section

namespace DelaunayChains.LabelExtension.ProductReplay

theorem block_lengths :
    Data.size = 56 * 32 + 10 ∧
    (∀ i : Fin 56, Data.block i.val >>> (144 * 32) = 1) ∧
    Data.block 56 >>> (144 * 10) = 1 := by
  decide +kernel

def value (w : ℕ) : Option ℕ :=
  let i := w % 4096
  if i < Data.size then some ((Data.block (i / 32) >>> (144 * (i % 32))) % 2^144) else none

def direction (w : ℕ) : Option (ℤ × ℤ) := do
  return (Int.ofNat (← value w) - 2^143, Int.ofNat (← value (w >>> 12)) - 2^143)

def splitRight : (b : Bool) → ProductTree ProductLeaf b → ProductTree ProductLeaf b →
    Option (ProductTree ProductLeaf b)
  | true, l, r => some (.splitRight l r)
  | false, _, _ => none

def readTree (b : Bool) : ℕ → ℕ → Option (ProductTree ProductLeaf b × ℕ)
  | 0, _ => none
  | k + 1, w => do
    guard (16 ≤ w)
    let n := w >>> 4
    match w % 16 with
    | 0 =>
      let (l, n) ← readTree b k n
      let (r, n) ← readTree b k n
      return (.splitLeft l r, n)
    | 1 =>
      let (l, n) ← readTree b k n
      let (r, n) ← readTree b k n
      return (← splitRight b l r, n)
    | 2 => return (.leaf (.ball (← value n) (some (← value (n >>> 12)))), n >>> 24)
    | 3 => return (.leaf (.ball (← value n) none), n >>> 12)
    | 4 => return (.leaf (.diagonal (← direction n)), n >>> 24)
    | 5 => return (.leaf (.join false (← direction n)), n >>> 24)
    | 6 => return (.leaf .axial, n)
    | _ => none

def decode (b : Bool) (w : ℕ) : Option (ProductTree ProductLeaf b) := do
  let (t, n) ← readTree b 64 w
  if n = 1 then some t else none

theorem decode_eq_some_iff {b : Bool} {w : ℕ} {t : ProductTree ProductLeaf b} :
    decode b w = some t ↔ readTree b 64 w = some (t, 1) := by
  cases he : readTree b 64 w with
  | none => simp [decode, he]
  | some pair =>
    obtain ⟨s, n⟩ := pair
    by_cases hn : n = 1 <;> simp [decode, he, hn]

def task (p : BoundaryProduct) := decode p.domain.second.varies (Data.word p.domain)

theorem complete : ∀ p, (task p).isSome = true := by decide +kernel

def trees : ProductTrees ProductLeaf := fun p => (task p).get (complete p)

theorem read_word (p : BoundaryProduct) :
    readTree p.domain.second.varies 64 (Data.word p.domain) = some (trees p, 1) :=
  decode_eq_some_iff.mp (Option.some_get (complete p)).symm

def count (test : ProductLeaf → Bool) : ℕ :=
  ∑ p, ((trees p).leaves .unit .unit).countP (fun x => test x.1)

def axialEnds (p : BoundaryProduct) : Bool :=
  ((trees p).leaves .unit .unit).all fun
    | (.axial, I, _) => decide (I.hi = 1 / 8)
    | _ => true

set_option synthInstance.maxSize 512 in
theorem checks :
    (∀ p, trees.validAt p = true) ∧ (∀ p, axialEnds p = true) ∧
    (∑ p, (trees p).splits) = 5859 ∧
    (∀ p, (trees p).depth ≤ 21) ∧ (∃ p, (trees p).depth = 21) ∧
    count (fun | .ball .. => true | _ => false) = 5323 ∧
    count (fun | .diagonal .. => true | _ => false) = 528 ∧
    count (fun | .join .. => true | _ => false) = 102 ∧
    count (fun | .axial => true | _ => false) = 2 := by
  decide +kernel

theorem validAt (p : BoundaryProduct) : trees.validAt p = true := checks.1 p

theorem leaf_count : (∑ p, ((trees p).leaves .unit .unit).length) = 5955 := by
  rw [trees.length_leaves, checks.2.2.1]

theorem axial_request {p : BoundaryProduct} {I J : ParamInterval}
    (ha : (.axial, I, J) ∈ (trees p).leaves .unit .unit) :
    (p.domain.first = (none, 0) ∨ p.domain.first = (none, 2)) ∧
    ProductLeaf.axial.requests p.domain I J =
      some [.projection p.domain.first 0 (1 / 8) ProductLeaf.horizontal] := by
  have hi : I.hi = 1 / 8 := of_decide_eq_true (List.all_eq_true.mp (checks.2.1 p) _ ha)
  have hv : (ProductLeaf.axial.requests p.domain I J).isSome = true :=
    List.all_eq_true.mp (validAt p) _ ha
  cases hb : p.domain.second <;> simp [ProductLeaf.requests, hb] at hv
  exact ⟨hv.2, by simp [ProductLeaf.requests, hb, hv, hi]⟩

end DelaunayChains.LabelExtension.ProductReplay
