module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedCharge
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedDistance
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedHinges
import Mathlib.Order.Hom.Set

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter Real
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)
  {m : ℕ} {T : AuxiliaryTest m}

theorem mem_thresholdFamily_of_tieSuppression
    (s : C.contractedDevelopment.TieSuppression T) :
    ⟨m, T⟩ ∈ thresholdFamily M B r₀ :=
  ⟨(s.charge_le M).trans C.contractedDevelopment_charge_le,
    C.contractedDevelopment_terminalDistance_mem.1.trans s.terminalDistance_le⟩

theorem counts_of_tieSuppression (s : C.contractedDevelopment.TieSuppression T) :
    D.blockCount = n ∧ m = D.blockCount := by
  have hcost := (Nat.add_le_add_right (s.charge_add_le M) _).trans
    C.contractedDevelopment_charge_add_le_leastBudget
  rw [D.threshold.charge_eq D.prices (C.mem_thresholdFamily_of_tieSuppression s)] at hcost
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 3) D.reserve
  refine ⟨D.blockCount_le.eq_or_lt.resolve_right fun h => ?_,
    s.le.eq_or_lt.resolve_right fun h => ?_⟩
  · have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) hM) (Nat.sub_pos_of_lt h)
    omega
  · have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hM) (Nat.sub_pos_of_lt h)
    omega

theorem no_deletions_or_ties :
    D.blockCount = n ∧ C.contractedDevelopment.StrictlyLegal := by
  obtain ⟨m, _, T, ⟨s⟩⟩ :=
    C.contractedDevelopment.exists_tieSuppression C.contractedDevelopment_weaklyLegal
  obtain ⟨h, hm⟩ := C.counts_of_tieSuppression s
  exact ⟨h, s.eq_iff_strictlyLegal.mp hm⟩

theorem contractedDevelopment_strictlyLegal : C.contractedDevelopment.StrictlyLegal :=
  C.no_deletions_or_ties.2

end CellLimits

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

theorem blockCount_eq : D.blockCount = n := by
  obtain ⟨φ, ⟨C⟩⟩ := D.exists_cellLimits
  exact C.no_deletions_or_ties.1

theorem strictMono_u : StrictMono D.u :=
  D.blockCount_eq_iff.mp D.blockCount_eq

theorem strictMono_blockIndex : StrictMono D.blockIndex := by
  intro i j hij
  rw [← D.blockMark.lt_iff_lt, D.blockMark_blockIndex, D.blockMark_blockIndex]
  exact D.strictMono_u hij

def separatorEquiv : Fin n ≃o Fin D.blockCount :=
  StrictMono.orderIsoOfRightInverse D.blockIndex D.strictMono_blockIndex
    D.blockFirst D.blockIndex_blockFirst

@[simp] theorem blockFirst_blockIndex (i : Fin n) :
    D.blockFirst (D.blockIndex i) = i :=
  D.strictMono_blockIndex.injective (D.blockIndex_blockFirst _)

@[simp] theorem blockLast_blockIndex (i : Fin n) :
    D.blockLast (D.blockIndex i) = i :=
  D.strictMono_blockIndex.injective (D.blockIndex_blockLast _)

theorem survivingCell_incident (i : Fin n) :
    D.survivingCell (D.blockIndex i).castSucc = i.castSucc ∧
      D.survivingCell (D.blockIndex i).succ = i.succ := by
  rw [D.survivingCell_castSucc, D.survivingCell_succ, D.blockFirst_blockIndex,
    D.blockLast_blockIndex]
  exact ⟨rfl, rfl⟩

theorem survivingCell_surjective : Function.Surjective D.survivingCell := by
  intro k
  rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
  · exact ⟨_, (D.survivingCell_incident i).1⟩
  · exact ⟨_, D.survivingCell_last⟩

def survivingCellEquiv : Fin (D.blockCount + 1) ≃o Fin (n + 1) :=
  StrictMono.orderIsoOfSurjective D.survivingCell D.survivingCell.strictMono
    D.survivingCell_surjective

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def contractedTest : AuxiliaryTest D.blockCount :=
  ⟨C.contractedDevelopment, C.contractedDevelopment_strictlyLegal⟩

theorem contractedTest_mem : ⟨D.blockCount, C.contractedTest⟩ ∈ thresholdFamily M B r₀ :=
  ⟨C.contractedDevelopment_charge_le, C.contractedDevelopment_terminalDistance_mem.1⟩

theorem tendsto_distance_contractedTest :
    Tendsto (fun t => (D.test t).distance) atTop (𝓝 C.contractedTest.distance) :=
  C.tendsto_distance_contractedDevelopment

@[simp] theorem contractedTest_separator (i : Fin n) :
    C.contractedTest.separator (D.separatorEquiv i) = D.separator i :=
  C.contractedDevelopment_separator_blockIndex i

theorem tendsto_separatorTriples_contractedTest :
    Tendsto (fun t => (D.test t).separatorTriples) atTop
      (𝓝 (C.contractedTest.separatorTriples ∘ D.separatorEquiv)) := by
  simp only [Function.comp_def, AuxiliaryDevelopment.separatorTriples, C.contractedTest_separator]
  exact D.converges

theorem contractedTest_separatorSumSq :
    C.contractedTest.separatorSumSq = ∑ i, (‖D.U i‖ ^ 2 + ‖D.L i‖ ^ 2) := by
  unfold AuxiliaryDevelopment.separatorSumSq
  rw [← Equiv.sum_comp D.separatorEquiv.toEquiv]
  simp only [OrderIso.coe_toEquiv, C.contractedTest_separator]
  rfl

theorem tendsto_separatorSumSq_contractedTest :
    Tendsto (fun t => (D.test t).separatorSumSq) atTop (𝓝 C.contractedTest.separatorSumSq) := by
  rw [C.contractedTest_separatorSumSq]
  exact D.tendsto_separatorSumSq

end CellLimits

theorem IsAuxiliaryThreshold.exists_contractedTest_limit (hr : IsAuxiliaryThreshold M B r₀)
    (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (F : ℕ → Σ m, AuxiliaryTest m)
    (hF : ∀ t, F t ∈ thresholdFamily M B r₀) :
    ∃ (n : ℕ) (φ : ℕ ↪o ℕ) (D : SeparatorLimits M B r₀ n) (C : CellLimits D),
      (∀ t, F (φ t) = ⟨n, D.test t⟩) ∧
      ⟨D.blockCount, C.contractedTest⟩ ∈ thresholdFamily M B r₀ ∧
      Tendsto (fun t => (F (φ t)).2.distance) atTop (𝓝 C.contractedTest.distance) ∧
      Tendsto (fun t => (D.test t).separatorTriples) atTop
        (𝓝 (C.contractedTest.separatorTriples ∘ D.separatorEquiv)) ∧
      Tendsto (fun t => (F (φ t)).2.separatorSumSq) atTop (𝓝 C.contractedTest.separatorSumSq) := by
  obtain ⟨n, φ, D, ⟨C⟩, hφ⟩ := hr.exists_cellLimits hw hM F hF
  exact ⟨n, φ, D, C, hφ, C.contractedTest_mem,
    C.tendsto_distance_contractedTest.congr fun t => by rw [hφ t],
    C.tendsto_separatorTriples_contractedTest,
    C.tendsto_separatorSumSq_contractedTest.congr fun t => by rw [hφ t]⟩

end DelaunayDirect.SaturatedPrice
