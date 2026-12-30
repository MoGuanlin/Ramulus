module

public import DelaunayChains.Basic

@[expose] public section

namespace DelaunayChains.LabelExtension

structure MainEndOrdinates (A Y : Pt) : Prop where
  short_lo : -76 / 1000 < y A
  long_hi : y Y < -817 / 1000

structure SwitchEndpoints (E B D : Pt) : Prop where
  apex_x_lo : 909 / 1000 < x E
  apex_y : 4153 / 10000 < y E ∧ y E < 4154 / 10000
  start_x_lo : 543 / 1000 < x B
  start_y_lo : -840 / 1000 < y B
  start_y_hi : y B < -839 / 1000
  end_x_lo : 932 / 1000 < x D
  end_y : 361 / 1000 < y D ∧ y D < 362 / 1000

structure OutgoingEndpoints (A Y o₀ o₁ : Pt) (r₀ : ℝ) : Prop where
  short_x_hi : x A < 933 / 1000
  short_y_hi : y A < 363 / 1000
  long_x_hi : x Y < 920 / 1000
  long_y_lo : 408 / 1000 < y Y
  center_x_lo : 888 / 1000 < x o₀
  center_y_lo : 374 / 1000 < y o₀
  center_x_hi : x o₁ < 892 / 1000
  center_y_hi : y o₁ < 376 / 1000
  radius_hi : r₀ < 47 / 1000

structure PeriodTipBounds (τ : Pt) : Prop where
  abscissa : 9337 / 10000 < x τ ∧ x τ < 9338 / 10000
  ordinate : 3643 / 10000 < y τ ∧ y τ < 3644 / 10000

structure PeriodScaleBounds (κ : ℝ) : Prop where
  lower : 37 / 1000 < κ
  upper : κ < 371 / 10000

structure PlacementBounds (O : Pt) (R : ℝ) : Prop where
  origin_x_lo : 509 / 1000 < x O
  origin_y_hi : y O < -321 / 1000
  scale_hi : R < 592 / 1000

inductive ProductRow where
  | radius (left mid right a : ℝ)
  | separation (dx dy diff a b : ℝ)
  | projection (vx vy dx dy width : ℝ)

def ProductRow.holds : ProductRow → Prop
  | .radius left mid right a => mid - left ≤ a ∧ right - mid ≤ a
  | .separation dx dy diff a b =>
      0 < 13 / 10 * (Real.sqrt (dx ^ 2 + dy ^ 2) - a - b) - |diff| - a - b
  | .projection vx vy dx dy width =>
      let len := Real.sqrt (dx ^ 2 + dy ^ 2)
      0 < 13 / 10 * (vx * dx + vy * dy - len * width) - len

structure ProductBounds {n : ℕ} (row : Fin n → ProductRow) : Prop where
  check : ∀ i, (row i).holds

end DelaunayChains.LabelExtension
