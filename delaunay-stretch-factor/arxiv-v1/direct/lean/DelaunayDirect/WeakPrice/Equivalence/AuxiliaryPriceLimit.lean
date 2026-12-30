module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryUniformEstimate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set Filter SaturatedPrice
open scoped Topology

variable {V : ℝ} {w : ℝ → ℝ → ℝ} {j M B : ℕ}

variable {W : ℕ → ℝ} {scores : ℕ → Set ℝ}
  (hW : ∀ j ≥ 32, W j = sSup (insert 1 (scores j)))
  (hlift : ∀ j ≥ 32, HasScoreLifts j (scores j))
  (hne : weakPrices.Nonempty) (hlower : 1.59349860184618 < sInf weakPrices)
  (hbracket : ∀ j ≥ 32, sInf weakPrices ≤ W j + 3 * (1 / 2 : ℝ) ^ j)

namespace SaturatedPrice

include hW hlift hbracket

section

include hne

include hlower

theorem weakPrice_le_of_exists_passing (hw : ∃ w, Passes V w) : sInf weakPrices ≤ V :=
  price_le_of_exists_passing hw (auxiliarySelection hW hlift hne hlower hbracket)
    (fun _ hp => hp.uniformEstimate) hbracket

theorem Passes.weakPrice_le (hw : Passes V w) : sInf weakPrices ≤ V :=
  weakPrice_le_of_exists_passing hW hlift hne hlower hbracket ⟨w, hw⟩

end

end SaturatedPrice

include hW hlift hne hlower hbracket in
theorem DirectUpperNumericCert.weakPrice_le_U_star {R : ODERootData}
    (C : DirectUpperNumericCert R) : sInf weakPrices ≤ R.U_star :=
  C.w_passes.weakPrice_le hW hlift hne hlower hbracket

end DelaunayDirect
