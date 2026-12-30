module

public import DelaunayChains.MaximalChain.Attainment
public import DelaunayChains.MaximalChain.PairedCurvature
public import DelaunayChains.MaximalChain.NoAdjacentZeros

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Side

theorem isGreatest_restrictedRatios {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {r : ℝ | ∃ (n : ℕ) (C : DiskChain n), n + 1 ≤ k ∧
      railHalfDiff C ∈ (turnPolytope (railMean C) C.h).extremePoints ℝ ∧
      (∀ j : Fin n, 0 < C.rail j.castSucc upper + C.rail j.succ upper ∧
        0 < C.rail j.castSucc lower + C.rail j.succ lower) ∧
      (∑ i, railMean C i) / C.L = r} (R_n k) := by
  obtain ⟨⟨n, C, hn, he⟩, hub⟩ := isGreatest_chainRatios hk
  have hm := (div_eq_iff C.L_pos.ne').mp he
  have hv := vertex_of_maximizer hn hm
  refine ⟨⟨n, C, hn, hv, adjacent_rails_pos_of_maximizer hn hm, ?_⟩, ?_⟩
  · rwa [← P_eq_sum_railMean hv.1]
  · rintro _ ⟨m, D, hd, hvertex, _, rfl⟩
    exact hub ⟨m, D, hd, by rw [P_eq_sum_railMean hvertex.1]⟩

end DelaunayChains.MaximalChain
