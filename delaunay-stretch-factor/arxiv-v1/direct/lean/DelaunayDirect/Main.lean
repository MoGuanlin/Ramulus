module

public import DelaunayDirect.WeakPrice.Bridge.ExactPrice
import Mathlib.Topology.Order.IsLUB

@[expose] public section

namespace DelaunayDirect

open Geometry WeakPrice
open Filter Topology

variable (R : ODERootData) (C : InitialReading.InitialNumericCert)
  (hL : DirectLowerNumericCert R) (hU : DirectUpperNumericCert R)

include C hL in
theorem direct_delaunay_lower_bound_gp : R.U_star ≤ C_D_gp :=
  LowerGP.U_star_le_C_D_gp hL
    (Repair.bddAbove_stretchSet (InitialReading.exists_weakReading_639_400 C) _)

include C hU

theorem direct_delaunay_upper_bound : C_D ≤ R.U_star :=
  Repair.C_D_le_U_star C (DirectLowerNumericCert.ofUpperTrace hU.trace) hU

include hL

theorem direct_delaunay_suprema : C_D = R.U_star ∧ C_D_gp = R.U_star := by
  have hW := InitialReading.exists_weakReading_639_400 C
  have hlo := direct_delaunay_lower_bound_gp R C hL
  have hgp := C_D_gp_le_C_D (Repair.bddAbove_stretchSet hW _)
  have hhi := direct_delaunay_upper_bound R C hU
  exact ⟨le_antisymm hhi (hlo.trans hgp), le_antisymm (hgp.trans hhi) hlo⟩

theorem exact_direct_delaunay_stretch :
    C_D = R.U_star ∧ C_D_gp = R.U_star ∧
    1.59349860184618 < C_D ∧ C_D < 1.59349860184619 ∧
    C_D ∉ stretchSet (fun _ => True) ∧ C_D_gp ∉ stretchSet GeneralPosition ∧
    ∀ {S : Finset Point} (D : LegalDelaunay S),
      ∃ ε > 0, ∀ p q : S, p ≠ q → d_D D p q / dist p q ≤ R.U_star - ε := by
  obtain ⟨hd, hgp⟩ := direct_delaunay_suprema R C hL hU
  rw [hd, hgp]
  exact ⟨rfl, rfl, R.price_bracket.1, R.price_bracket.2,
    Repair.U_star_notMem_stretchSet C hL hU _, Repair.U_star_notMem_stretchSet C hL hU _,
    fun D => Repair.exists_stretch_gap_U_star C hL hU D⟩

end DelaunayDirect
