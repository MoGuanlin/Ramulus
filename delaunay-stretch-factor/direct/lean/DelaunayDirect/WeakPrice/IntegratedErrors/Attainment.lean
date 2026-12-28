module

public import DelaunayDirect.WeakPrice.IntegratedErrors.LimitResiduals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Filter Set
open scoped Topology

variable {U₀ V : ℝ} (hW : ∃ f, IsWeakReading f U₀)

section Prices

include hW

theorem eventually_ν_mem_Icc : ∀ᶠ m in atTop, ν m ∈ Icc 1 V_W := by
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact ⟨one_mem_lowerBounds_cappedPrices m (ν_mem_cappedPrices hW hm), ν_le_V_W hW hm⟩

theorem mem_weakPrices_of_tendsto_ν {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (ht : Tendsto m atTop atTop) (hV : Tendsto (ν ∘ m) atTop (𝓝 V)) :
    V ∈ weakPrices := by
  obtain ⟨p, hp, he, -⟩ := exists_minimizers_tendsto_A_zero hW hm ht
  exact Trial.Capped.mem_weakPrices_of_tendsto ht (Eventually.of_forall hp)
    (hV.congr fun i => (he i).symm)

theorem mem_weakPrices_of_mapClusterPt_ν (hV : MapClusterPt V atTop ν) :
    V ∈ weakPrices := by
  obtain ⟨σ, hσ, hs⟩ := hV.tendsto_subseq
  exact mem_weakPrices_of_tendsto_ν hW (m := fun i => σ (i + 2))
    (fun i => (Nat.le_add_left 2 i).trans (hσ.id_le _))
    (hσ.tendsto_atTop.comp (tendsto_add_atTop_nat 2)) (hs.comp (tendsto_add_atTop_nat 2))

theorem eq_V_W_of_mapClusterPt_ν (hV : MapClusterPt V atTop ν) : V = V_W := by
  obtain ⟨f, hf⟩ := mem_weakPrices_of_mapClusterPt_ν hW hV
  exact le_antisymm (isClosed_Icc.mem_of_mapClusterPt hV (eventually_ν_mem_Icc hW)).2 hf.V_W_le

theorem V_W_mem_weakPrices : V_W ∈ weakPrices := by
  obtain ⟨V, -, hV⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently
    (eventually_ν_mem_Icc hW).frequently
  rw [← eq_V_W_of_mapClusterPt_ν hW hV]
  exact mem_weakPrices_of_mapClusterPt_ν hW hV

end Prices

end DelaunayDirect.WeakPrice.IntegratedErrors
