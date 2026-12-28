module

public import DelaunayStretch.Shape.BudgetOppositeStationarity

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Side
open scoped Topology

variable {m n : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))} {j : Fin n}

namespace UnusedOrdinaryGate

variable (h : C.UnusedOrdinaryGate m marks j) (ho : C.OppositeTies j)
include h ho

theorem isLocalMin_commonCostSpan :
    IsLocalMin (fun s => C.commonCostSpan j s - s / B_m m) 0 :=
  ho.isLocalMin_commonCostSpan_of_min_cost_sub_le (B_m_pos h.maximizer.one_le_budget)
    (h.eventually_min_cost_sub_le ho)

theorem deriv2_commonCostSpan_nonneg : 0 ≤ deriv (deriv (C.commonCostSpan j)) 0 :=
  (ho.derivatives_of_isLocalMin_commonCostSpan (h.isLocalMin_commonCostSpan ho)).2

theorem oppositeM_nonpos_or :
    C.oppositeM j ≤ 0 ∨ (C.symmetry .reverse).oppositeM j.rev ≤ 0 := by
  by_contra! hp
  exact (ho.deriv2_commonCostSpan_neg_of_oppositeM_pos hp.1 hp.2).not_ge
    (h.deriv2_commonCostSpan_nonneg ho)

theorem normalAngle_neg : C.normalAngle j < 0 := by
  by_contra! hφ
  obtain ⟨hl, hr⟩ := ho.oppositeM_pos_of_nonneg_tilt hφ
  exact (h.oppositeM_nonpos_or ho).elim hl.not_ge hr.not_ge

end UnusedOrdinaryGate
end DelaunayStretch.DiskChain
