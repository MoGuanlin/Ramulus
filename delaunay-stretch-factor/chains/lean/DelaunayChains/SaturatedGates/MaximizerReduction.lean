import DelaunayChains.SaturatedGates.AdjacentRails
import DelaunayChains.SaturatedGates.MaximizerVertex
import DelaunayChains.SaturatedGates.ReversedGate

noncomputable section
namespace DelaunayChains.SaturatedGates
open Interfaces Ladder Side

variable {n N : ℕ} {C : DiskChain n}

structure MaximalSlackWedge (B : MaximalChainContract) (N : ℕ) (C : DiskChain n) (j : Fin n) : Prop where
  count : n ≤ N
  maximal : C.P = B.K_cap N * C.L
  balanced : Balanced C
  slack : |C.d j.castSucc.succ| < C.g j.castSucc.succ
  unused : ¬Critical C.weight (.rung j)
  left : Wedge C j.castSucc upper

theorem reduce_slack_gate_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (j : Fin n)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ) :
    ∃ (A : DiskChain n) (k : Fin n),
      (((A = C ∨ A = reflect C) ∧ k = j) ∨
       ((A = reverseChain C ∨ A = reverseChain (reflect C)) ∧ k = j.rev)) ∧
      MaximalSlackWedge B N A k ∧ (PositivePair A k.succ ∨ Wedge A k.succ lower) := by
  obtain ⟨A, k, hsym, hm, ha, hk, hu, hl, hr⟩ :=
    reduce_slack_gate C j hmax (balanced_of_maximal B hn hmax) hs
      (blockCondition_of_maximal B hn hmax) (adjacent_rails_of_maximal B hn hmax j)
  exact ⟨A, k, hsym, ⟨hn, hm, ha, hk, hu, hl⟩, hr⟩

theorem isSigned_or_slack_wedge_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) :
    C.IsSigned ∨ ∃ (A : DiskChain n) (k : Fin n),
      MaximalSlackWedge B N A k ∧ (PositivePair A k.succ ∨ Wedge A k.succ lower) := by
  have h := balanced_of_maximal B hn hmax
  by_cases hu : ∀ j : Fin n, Critical C.weight (.rung j)
  · exact .inl (h.isSigned_iff.mpr hu)
  obtain ⟨j, hj⟩ := not_forall.mp hu
  have hs := (h.gate_le j).lt_of_ne (mt (h.critical_iff j).mpr hj)
  obtain ⟨A, k, _, hw, hr⟩ := reduce_slack_gate_of_maximal B hn hmax j hs
  exact .inr ⟨A, k, hw, hr⟩

theorem isSigned_of_at_most_two_disks (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (hsmall : n ≤ 1) : C.IsSigned := by
  rcases isSigned_or_slack_wedge_of_maximal B hn hmax with h | ⟨A, k, hw, _⟩
  · exact h
  · have hk : k.castSucc = 0 := Fin.ext (Nat.lt_one_iff.mp (k.isLt.trans_le hsmall))
    exact (hw.left.internal.1 hk).elim

end DelaunayChains.SaturatedGates
