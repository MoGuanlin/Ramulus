import DelaunayChains.MaximalChain.Extrema
import DelaunayChains.Interfaces

namespace DelaunayChains.MaximalChain

noncomputable def maximalChainContract : Interfaces.MaximalChainContract where
  K_cap N := R_n (N + 1)
  le_K_cap _ _ hn C := P_le_R_mul_L C (Nat.succ_le_succ hn)
  attained N := by
    obtain ⟨n, C, hn, hc, hp⟩ := exists_normalized_maximizer N
    have hk := Nat.succ_le_succ hn
    have hm : C.P = R_n (N + 1) * C.L := by rw [hc.L_eq_one, mul_one, hp]
    obtain ⟨hfinal, hbound⟩ := balance_of_maximizer hk hm
    exact ⟨n, C, hn, hm, hfinal, hbound, adjacent_rails_pos_of_maximizer hk hm⟩

end DelaunayChains.MaximalChain
