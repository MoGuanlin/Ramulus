module

public import DelaunayChains.LabelExtension.NumericAux
public import DelaunayChains.LabelExtension.ProductRequests
public import DelaunayChains.LabelExtension.ProjectionBounds
import DelaunayChains.LabelExtension.ReflectedProjection
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Real
open scoped InnerProductSpace

namespace ProductLeaf

def radius (a : ℕ) : ℝ := a / 10 ^ 42

def direction (w : ℤ × ℤ) : Pt := !₂[(w.1 : ℝ) / 10 ^ 42, (w.2 : ℝ) / 10 ^ 42]

theorem direction_horizontal : direction horizontal = !₂[1, 0] := by
  norm_num [direction, horizontal]

end ProductLeaf

namespace ProductRow

theorem separation_iff (dx dy diff a b : ℝ) :
    (separation dx dy diff a b).holds ↔
      |diff| + a + b < K₀ * (√(dx ^ 2 + dy ^ 2) - a - b) := by
  rw [holds, ← sub_add_eq_sub_sub, ← sub_add_eq_sub_sub, sub_pos, add_assoc,
    show (K₀ : ℝ) = 13 / 10 by norm_num [K₀]]

def tangentRow (v : ℝ → Pt) (l r : ℚ) (d : Pt) : ProductRow :=
  let u := v ((l + r) / 2 : ℚ)
  .projection (x u) (y u) (x d) (y d) (r - l : ℚ)

theorem tangentRow_iff (v : ℝ → Pt) (l r : ℚ) (d : Pt) :
    (tangentRow v l r d).holds ↔ ProjectionTest v l r d := by
  have hs : x d ^ 2 + y d ^ 2 = ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_coordinates, sq, sq]
  simp only [tangentRow, holds, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_sub,
    hs, sqrt_sq (norm_nonneg d), ← inner_coordinates, sub_pos,
    ← show (K₀ : ℝ) = 13 / 10 by norm_num [K₀]]
  refine ⟨fun hm => ⟨norm_pos_iff.mpr ?_, hm⟩, fun h => h.margin⟩
  rintro rfl
  simp at hm

def pairRow (z z' : Pt) (f g a b : ℝ) : ProductRow :=
  .separation (x z - x z') (y z - y z') (f - g) a b

theorem pairRow_iff (z z' : Pt) (f g a b : ℝ) :
    (pairRow z z' f g a b).holds ↔ |f - g| + a + b < K₀ * (dist z z' - a - b) := by
  rw [pairRow, separation_iff, ← dist_sq_coordinates, sqrt_sq dist_nonneg]

def rayRow (z : Pt) (f a : ℝ) : ProductRow :=
  .separation (x z) (max 0 (1 - |y z|)) f a 0

theorem rayRow_iff (z : Pt) (f a : ℝ) :
    (rayRow z f a).holds ↔
      |f| + a < K₀ * (√(x z ^ 2 + max 0 (1 - |y z|) ^ 2) - a) := by
  rw [rayRow, separation_iff, add_zero, sub_zero]

end ProductRow

def ProductMargin.row (Z : BoundaryCurve → ℝ → Pt) (B : BoundaryCurve → ℝ → ℝ)
    (V : BoundaryCurve → ℝ → Pt) (T : Pt) (L tailRadius : ℝ) : ProductMargin → ProductRow
  | .radius c I a => .radius (B c I.lo) (B c I.mid) (B c I.hi) (ProductLeaf.radius a)
  | .curves c I a c' J b =>
      .pairRow (Z c I.mid) (Z c' J.mid) (B c I.mid) (B c' J.mid)
        (ProductLeaf.radius a) (ProductLeaf.radius b)
  | .tail c I a => .pairRow (Z c I.mid) T (B c I.mid) L (ProductLeaf.radius a) tailRadius
  | .rays c I a => .rayRow (Z c I.mid) (B c I.mid) (ProductLeaf.radius a)
  | .projection c l r w => .tangentRow (V c) l r (ProductLeaf.direction w)

namespace ProductReplay

def rows (row : ProductMargin → ProductRow) (p : BoundaryProduct)
    (i : Fin (numericMargins p).length) : ProductRow :=
  row ((numericMargins p).get i)

theorem bounds_iff (row : ProductMargin → ProductRow) (ok : ProductMargin → Prop)
    (hrow : ∀ m, (row m).holds ↔ ok m)
    (axial : ∀ c, c = (none, 0) ∨ c = (none, 2) →
      ok (.projection c 0 (1 / 8) ProductLeaf.horizontal)) (p : BoundaryProduct) :
    ProductBounds (rows row p) ↔ ∀ m ∈ trees.margins p, ok m := by
  rw [margins_iff_numeric p ok axial, List.forall_mem_iff_get]
  exact ⟨fun h i => (hrow _).mp (h.check i), fun h => ⟨fun i => (hrow _).mpr (h i)⟩⟩

end ProductReplay
end DelaunayChains.LabelExtension
