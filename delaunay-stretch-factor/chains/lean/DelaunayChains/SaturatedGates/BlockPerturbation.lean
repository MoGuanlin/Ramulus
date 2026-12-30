import DelaunayChains.SaturatedGates.MaximizerBalance
import DelaunayChains.SaturatedGates.PairedCoordinates

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology

variable {n : ℕ} {i j : Fin (n + 1)} {p q : Fin (n + 2)} {C : DiskChain n}

private theorem tendsto_neg_zero : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
  simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)

private theorem eventually_abs_add_lt {x b : ℝ} (h : |x| < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |x + t| < b := by
  have hc : ContinuousAt (fun t : ℝ => |x + t|) 0 := by fun_prop
  exact hc.eventually_lt continuousAt_const (by simpa using h)

theorem eventually_blockPerturbation_mem_of_strict {z m : Fin (n + 1) → ℝ} {h : Fin (n + 2) → ℝ}
    (hz : z ∈ balancePolytope m h) (hij : i < j) (hi : |z i| < m i) (hj : |z j| < m j)
    (hs : ∀ k, i.succ ≤ k → k ≤ j.castSucc → |Fin.partialSum z k| < h k) :
    ∀ᶠ t in 𝓝 (0 : ℝ), blockPerturbation z i j t ∈ balancePolytope m h := by
  have hbox : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, |blockPerturbation z i j t k| ≤ m k := by
    filter_upwards [eventually_abs_add_lt hi,
      tendsto_neg_zero.eventually (eventually_abs_add_lt hj)] with t ht ht'
    intro k
    rcases eq_or_ne k i with rfl | hki
    · rw [blockPerturbation_left z hij]
      exact ht.le
    rcases eq_or_ne k j with rfl | hkj
    · rw [blockPerturbation_right z hij, sub_eq_add_neg]
      exact ht'.le
    rw [blockPerturbation_other z hki hkj]
    exact hz.1 k
  have hgate : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a : Fin n,
      |Fin.partialSum (blockPerturbation z i j t) a.castSucc.succ| ≤ h a.castSucc.succ := by
    refine eventually_all.mpr fun a => ?_
    by_cases hk : i.succ ≤ a.castSucc.succ ∧ a.castSucc.succ ≤ j.castSucc
    · filter_upwards [eventually_abs_add_lt (hs _ hk.1 hk.2)] with t ht
      rw [partialSum_blockPerturbation z hij, ite_eq_left hk]
      exact ht.le
    refine Eventually.of_forall fun t => ?_
    rw [partialSum_blockPerturbation z hij, ite_eq_right hk, add_zero]
    exact hz.2.1 a
  filter_upwards [hbox, hgate] with t hb hg
  exact ⟨hb, hg, (partialSum_blockPerturbation_last z hij t).trans hz.2.2⟩

theorem IsBlock.strict_gate (hb : IsBlock C p q) (h : Balanced C)
    {k : Fin (n + 2)} (hpk : p < k) (hkq : k < q) :
    |Fin.partialSum (railImbalance C) k| < C.h k := by
  have hlt := (h.abs_d_le k).lt_of_ne fun he => hb.interior k hpk hkq (.inr (.inr he))
  rw [partialSum_railImbalance, DiskChain.h, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  exact (div_lt_div_iff_of_pos_right two_pos).mpr hlt

theorem IsBlock.eventually_blockPerturbation_mem (hb : IsBlock C p q) (h : Balanced C)
    (hpi : p ≤ i.castSucc) (hij : i < j) (hjq : j.succ ≤ q)
    (hi : StrictBox C i) (hj : StrictBox C j) :
    ∀ᶠ t in 𝓝 (0 : ℝ), blockPerturbation (railImbalance C) i j t ∈
      balancePolytope (railMean C) C.h := by
  refine eventually_blockPerturbation_mem_of_strict ((railImbalance_mem_iff C).mpr h) hij hi hj ?_
  intro k hik hkj
  exact hb.strict_gate h ((Fin.le_castSucc_iff.mp hpi).trans_le hik)
    (hkj.trans_lt (Fin.castSucc_lt_iff_succ_le.mpr hjq))

theorem blockCondition_of_extremePoint
    (he : railImbalance C ∈ (balancePolytope (railMean C) C.h).extremePoints ℝ) :
    BlockCondition C := by
  have h := (railImbalance_mem_iff C).mp he.1
  intro p q hb
  apply Set.not_nontrivial_iff.mp
  intro hpair
  obtain ⟨i, ⟨hpi, _, hi⟩, j, ⟨_, hjq, hj⟩, hij⟩ := hpair.exists_lt
  have hf := hb.eventually_blockPerturbation_mem h hpi hij hjq hi hj
  obtain ⟨t, ht, hp, hm⟩ := (hf.and (tendsto_neg_zero.eventually hf)).exists_gt
  exact not_mem_extremePoints_of_blockPerturbation hij ht hp hm he

end DelaunayChains.SaturatedGates
