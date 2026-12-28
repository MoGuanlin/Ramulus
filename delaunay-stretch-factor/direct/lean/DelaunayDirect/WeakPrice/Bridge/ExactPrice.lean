module

public import DelaunayDirect.WeakPrice.Bridge.PolygonBracket
public import DelaunayDirect.WeakPrice.Bridge.PolygonTrianglePath
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPriceLimit
public import DelaunayDirect.InitialReading
import Mathlib.Order.Bounds.Lattice
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace DelaunayDirect.WeakPrice.Repair

open Filter Set SaturatedPrice
open scoped Topology

private theorem polygon_formula :
    ∀ j ≥ 32, UnitPolygon.W j = sSup (insert 1 (UnitPolygon.scoreSet j)) :=
  fun _ _ => rfl

private theorem polygon_lifts :
    ∀ j ≥ 32, HasScoreLifts j (UnitPolygon.scoreSet j) :=
  fun j _ => UnitPolygon.hasScoreLifts j

variable {R : ODERootData} (C : InitialReading.InitialNumericCert)
  (hL : DirectLowerNumericCert R) {V : ℝ} {w : ℝ → ℝ → ℝ}
include C hL

variable (hU : DirectUpperNumericCert R) {S : Finset Point}
include hU

theorem V_W_le_U_star : V_W ≤ R.U_star := by
  have hW := InitialReading.exists_weakReading_639_400 C
  rw [V_W_eq_sInf_weakPrices]
  exact hU.weakPrice_le_U_star polygon_formula polygon_lifts (weakPrices_nonempty hW)
    (lower_lt_sInf_weakPrices hW hL) (polygon_upper_bracket hW le_rfl hL)

theorem C_D_le_U_star : C_D ≤ R.U_star :=
  (C_D_le_V_W (InitialReading.exists_weakReading_639_400 C)).trans (V_W_le_U_star C hL hU)

theorem exists_stretch_gap_U_star (D : LegalDelaunay S) :
    ∃ ε > 0, ∀ p q : S, p ≠ q → d_D D p q / dist p q ≤ R.U_star - ε :=
  exists_stretch_gap (InitialReading.exists_weakReading_639_400 C) R.price_bounds.1
    (V_W_le_U_star C hL hU) D

theorem U_star_notMem_stretchSet (K : Finset Point → Prop) : R.U_star ∉ stretchSet K :=
  notMem_stretchSet (InitialReading.exists_weakReading_639_400 C) R.price_bounds.1
    (V_W_le_U_star C hL hU) K

end DelaunayDirect.WeakPrice.Repair
