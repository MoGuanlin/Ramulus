module

public import DelaunayStretch.LowerBound.CircleOrder
public import DelaunayStretch.LowerBound.RailSamples
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Ladder Side

namespace DiskChain

variable {d : ℕ} (Q : DiskChain d)

theorem contact_mem_G_iff {a b : Fin (d + 2)} : Q.contact a ∈ Q.G b ↔ a = b := by
  refine ⟨fun h => Q.contacts.injective (congrArg x ?_), fun he => he ▸ Q.contact_mem_G b⟩
  cases b using Fin.cases with
  | zero => simpa [G, Q.start] using h
  | succ j =>
    cases j using Fin.lastCases with
    | last => simpa [G, Q.finish] using h
    | cast k => exact (Q.powerCell_power_eq_iff_on_axis k (Q.axis a)).mp (Q.power_eq_on_gate k h)

theorem exists_pos_rail (i : Fin (d + 1)) : ∃ s, 0 < Q.rail i s := by
  by_contra! h
  have he (s : Side) := (Q.rail_eq_zero_iff i s).mp
    ((h s).antisymm (Q.weight_nonneg (.rail i s)))
  have hg : Q.G i.castSucc = Q.G i.succ := by rw [G, G, he upper, he lower]
  exact i.castSucc_lt_succ.ne (Q.contact_mem_G_iff.mp (hg ▸ Q.contact_mem_G i.castSucc))

end DiskChain

namespace LowerBound.TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}
  {i : Fin (wingCount R n + wingCount R n + 1)} {a b : Pt} {T : Finset Pt}

theorem card_circleSamples_ge (hm : 0 < m) (i : Fin (wingCount R n + wingCount R n + 1)) :
    m + 1 ≤ (circleSamples C n m i).card := by
  obtain ⟨s, hs⟩ := (twoWingChain C n).exists_pos_rail i
  exact (card_arcSamples C hm hs).symm.trans_le
    (Finset.card_le_card (arcSamples_subset_circleSamples C m i s))

end LowerBound.TwoWingChain
end DelaunayStretch
