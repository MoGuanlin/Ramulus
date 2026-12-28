module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Set

inductive PriceSplit where
  | leaf
  | split (left right : PriceSplit)

namespace PriceSplit

def All (test : ℝ → ℝ → Prop) : PriceSplit → ℝ → ℝ → Prop
  | leaf, a, b => test a b
  | split l r, a, b => l.All test a ((a + b) / 2) ∧ r.All test ((a + b) / 2) b

theorem All.exists_cell {tree : PriceSplit} {test : ℝ → ℝ → Prop} {a b x : ℝ}
    (h : tree.All test a b) (hx : x ∈ Icc a b) :
    ∃ p q, Icc p q ⊆ Icc a b ∧ x ∈ Icc p q ∧ test p q := by
  induction tree generalizing a b with
  | leaf => exact ⟨a, b, Subset.rfl, hx, h⟩
  | split l r ihl ihr =>
    have hab := hx.1.trans hx.2
    rcases Icc_subset_Icc_union_Icc (b := (a + b) / 2) hx with hl | hr
    · obtain ⟨p, q, hs, hx', ht⟩ := ihl h.1 hl
      exact ⟨p, q, hs.trans (Icc_subset_Icc le_rfl (by linarith)), hx', ht⟩
    · obtain ⟨p, q, hs, hx', ht⟩ := ihr h.2 hr
      exact ⟨p, q, hs.trans (Icc_subset_Icc (by linarith) le_rfl), hx', ht⟩

def centralPolyTree (i : ℕ) : PriceSplit :=
  let pair := split leaf leaf
  let last := if i < 5 then split leaf pair else pair
  split leaf (split leaf (split (if i = 31 then pair else leaf) last))

def centralAnalyticTree (i : ℕ) : PriceSplit :=
  let last := if i = 31 then leaf else split leaf leaf
  split (split (split (split (split last leaf) leaf) leaf) leaf) leaf

end PriceSplit
end DelaunayStretch.Calibration
