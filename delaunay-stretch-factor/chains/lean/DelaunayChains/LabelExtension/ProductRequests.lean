module

public import DelaunayChains.LabelExtension.ProductReplay

@[expose] public section

namespace DelaunayChains.LabelExtension.ProductReplay

def numericMargins (p : BoundaryProduct) : List ProductMargin :=
  (((trees p).leaves .unit .unit).filter fun t => decide (t.1 ≠ .axial)).flatMap
    fun (a, I, J) => (a.requests p.domain I J).getD []

theorem margins_iff_numeric (p : BoundaryProduct) (ok : ProductMargin → Prop)
    (axial : ∀ c, c = (none, 0) ∨ c = (none, 2) →
      ok (.projection c 0 (1 / 8) ProductLeaf.horizontal)) :
    (∀ m ∈ trees.margins p, ok m) ↔ ∀ m ∈ numericMargins p, ok m := by
  constructor
  · intro h m hm
    obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hm
    exact h m (List.mem_flatMap.mpr ⟨t, (List.mem_filter.mp ht).1, hmem⟩)
  · intro h m hm
    obtain ⟨⟨a, I, J⟩, ha, hmem⟩ := List.mem_flatMap.mp hm
    change m ∈ (a.requests p.domain I J).getD [] at hmem
    rcases eq_or_ne a .axial with rfl | hn
    · obtain ⟨hc, he⟩ := axial_request ha
      rw [he, Option.getD_some, List.mem_singleton] at hmem
      rw [hmem]
      exact axial _ hc
    · exact h m (List.mem_flatMap.mpr
        ⟨(a, I, J), List.mem_filter.mpr ⟨ha, decide_eq_true hn⟩, hmem⟩)

def countMargins (test : ProductMargin → Bool) : ℕ :=
  ∑ p, (numericMargins p).countP test

theorem numeric_counts :
    (∑ p, (numericMargins p).length) = 16574 ∧
    countMargins (fun | .radius .. => true | _ => false) = 10519 ∧
    countMargins (fun | .curves .. => true | _ => false) = 5196 ∧
    countMargins (fun | .tail .. => true | _ => false) = 85 ∧
    countMargins (fun | .rays .. => true | _ => false) = 42 ∧
    countMargins (fun | .projection .. => true | _ => false) = 732 := by
  decide +kernel

end DelaunayChains.LabelExtension.ProductReplay
