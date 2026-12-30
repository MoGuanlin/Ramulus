module

public import DelaunayDirect.LowerGP.LowerBound
public import DelaunayDirect.UpperDirect.TerminalPrice
public import DelaunayDirect.WeakPrice.Bridge.RepairReadings
public import DelaunayDirect.WeakPrice.Repair.AccuracyAndBracket

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set TerminalRefinement
open scoped Topology

variable {S : Finset Point} {U₀ : ℝ}
  (hW : ∃ g, WeakPrice.IntegratedErrors.IsWeakReading g U₀)

namespace SaturatedPrice

theorem WeakReading.triangleComparison {P : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : WeakReading P f) :
    TriangleComparison P (readSide f) :=
  hf.regular.triangleComparison hf.squared hf.price.1 hf.kSecants.nonneg

theorem hasTriangleReadings : HasTriangleReadings weakPrices := by
  rintro P ⟨f, hf⟩
  exact ⟨f, hf.readingLaws, hf.triangleComparison⟩

theorem hasPentagonReadings : HasPentagonReadings weakPrices :=
  hasTriangleReadings.pentagons

theorem one_le_of_mem_weakPrices (P : ℝ) (hP : P ∈ weakPrices) : 1 ≤ P := by
  obtain ⟨_, hf⟩ := hP
  exact hf.price.1

include hW in
theorem weakPrices_nonempty : weakPrices.Nonempty := by
  rw [← WeakPrice.IntegratedErrors.weakPrices_eq]
  exact ⟨U₀, hW⟩

end SaturatedPrice

namespace WeakPrice.Repair

open SaturatedPrice

variable {l : Level}

theorem V_W_eq_sInf_weakPrices : V_W = sInf SaturatedPrice.weakPrices :=
  V_W_eq.trans IntegratedErrors.V_W_eq_sInf_weakPrices

include hW

theorem bddAbove_stretchSet (K : Finset Point → Prop) : BddAbove (stretchSet K) :=
  hasTriangleReadings.bddAbove_stretchSet (weakPrices_nonempty hW) one_le_of_mem_weakPrices K

theorem C_D_le_V_W : C_D ≤ V_W := by
  rw [V_W_eq_sInf_weakPrices]
  exact hasTriangleReadings.C_D_le_sInf (weakPrices_nonempty hW) one_le_of_mem_weakPrices

theorem direct_bounds : C_D_gp ≤ C_D ∧ C_D ≤ V_W ∧ V_W ≤ U₀ :=
  ⟨C_D_gp_le_C_D (bddAbove_stretchSet hW _), C_D_le_V_W hW,
    hW.elim fun _ hg => hg.repairWeakReading.V_W_le⟩

section Strict

variable {U : ℝ} (hU : 1 < U) (hprice : V_W ≤ U)
include hU hprice

theorem d_D_lt (D : LegalDelaunay S) (p q : S) (hpq : p ≠ q) :
    d_D D p q < U * dist p q :=
  hasPentagonReadings.d_D_lt (weakPrices_nonempty hW) hU
    (V_W_eq_sInf_weakPrices.ge.trans hprice) D p q hpq

theorem exists_stretch_gap (D : LegalDelaunay S) :
    ∃ ε > 0, ∀ p q : S, p ≠ q → d_D D p q / dist p q ≤ U - ε :=
  D.exists_stretch_gap (d_D_lt hW hU hprice D)

theorem notMem_stretchSet (K : Finset Point → Prop) : U ∉ stretchSet K :=
  hasPentagonReadings.notMem_stretchSet (weakPrices_nonempty hW) hU
    (V_W_eq_sInf_weakPrices.ge.trans hprice) K

end Strict

variable {R : ODERootData}

theorem lower_lt_sInf_weakPrices (hL : DirectLowerNumericCert R) :
    1.59349860184618 < sInf SaturatedPrice.weakPrices := by
  rw [← V_W_eq_sInf_weakPrices]
  obtain ⟨hgp, hd, _⟩ := direct_bounds hW
  exact (LowerGP.numeric_lower_bound hL (bddAbove_stretchSet hW _)).trans_le (hgp.trans hd)

variable (hcap : U₀ ≤ 639 / 400) (hL : DirectLowerNumericCert R)
include hcap hL

theorem priceBounds_of_weakReading : PriceBounds R.U_star := by
  obtain ⟨hl, hgp, hd⟩ := LowerGP.lower_bound_chain hL (bddAbove_stretchSet hW _)
  obtain ⟨_, hv, hu⟩ := direct_bounds hW
  exact ⟨hl, hgp, hd, hv, hu.trans hcap⟩

end WeakPrice.Repair

end DelaunayDirect
