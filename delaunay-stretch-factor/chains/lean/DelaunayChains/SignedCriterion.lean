import DelaunayChains.SignedCriterion.Sufficiency

namespace DelaunayChains.SignedCriterion

theorem sufficiency_of_saturation
    (caps : Interfaces.MaximalChainContract)
    (hSat : ∀ (N n : ℕ) (C : DiskChain n),
      n ≤ N → C.P = caps.K_cap N * C.L →
      C.d (Fin.last (n + 1)) = 0 →
      (∀ i : Fin (n + 1), |C.d i.castSucc| ≤ 2 * C.h i.castSucc) →
      (∀ j : Fin n, 0 < C.rail j.castSucc .upper + C.rail j.succ .upper ∧
                    0 < C.rail j.castSucc .lower + C.rail j.succ .lower) →
      C.IsSigned)
    {U : ℝ} (hU : ODEModel.L_pi2 ≤ U)
    (crit : Interfaces.SignedPotentialCriterion U) :
    ChainInequality U := by
  have hcap (N : ℕ) : caps.K_cap N ≤ U := by
    obtain ⟨n, C, hn, hP, hbal, hgate, hrail⟩ := caps.attained N
    apply (mul_le_mul_iff_left₀ C.L_pos).mp
    rw [← hP]
    cases n with
    | zero => exact C.P_one_le.trans (mul_le_mul_of_nonneg_right hU C.L_pos.le)
    | succ k => exact signed_chain_le crit C (hSat N (k + 1) C hn hP hbal hgate hrail)
  intro n C
  exact (caps.le_K_cap n n le_rfl C).trans (mul_le_mul_of_nonneg_right (hcap n) C.L_pos.le)

end DelaunayChains.SignedCriterion
