import DelaunayChains.SaturatedGates.BlockVertex
import DelaunayChains.SaturatedGates.PairedCurvature
import DelaunayChains.SaturatedGates.PairedVariation

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Interfaces

variable {n N : ℕ} {C : DiskChain n} {i j : Fin (n + 1)} {p q : Fin (n + 2)}

theorem IsBlock.exists_paired_variation_eq_P (hb : IsBlock C p q) (h : Balanced C)
    (hpi : p ≤ i.castSucc) (hij : i < j) (hjq : j.succ ≤ q)
    (hi : StrictBox C i) (hj : StrictBox C j) :
    ∃ A : ℝ → DiskChain n, A 0 = C ∧ ∀ᶠ t in 𝓝 0,
      PairedCompetitor C i j t (A t) ∧ PairedRails C i j t (A t).rail ∧
      Balanced (A t) ∧ (A t).P = C.P := by
  obtain ⟨A, h₀, _, hA⟩ := exists_paired_variation hij
    ((strictBox_iff C i).mp hi) ((strictBox_iff C j).mp hj)
  refine ⟨A, h₀, ?_⟩
  filter_upwards [hA, hb.eventually_blockPerturbation_mem h hpi hij hjq hi hj]
    with t ⟨hc, hr⟩ hm
  have ht := (hc.balanced_iff hr).mpr hm
  refine ⟨hc, hr, ht, ?_⟩
  rw [ht.P_eq_mean, h.P_eq_mean, hc.railMean_eq hr]

theorem blockCondition_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) : BlockCondition C := by
  have h := balanced_of_maximal B hn hmax
  have hK : 0 < B.K_cap N := (mul_pos_iff_of_pos_right C.L_pos).mp
    ((C.L_pos.trans_le C.L_le_P).trans_eq hmax)
  intro p q hb
  apply Set.not_nontrivial_iff.mp
  intro hpair
  obtain ⟨i, ⟨hpi, _, hi⟩, j, ⟨_, hjq, hj⟩, hij⟩ := hpair.exists_lt
  obtain ⟨A, _, hA⟩ := hb.exists_paired_variation_eq_P h hpi hij hjq hi hj
  apply pairedDistance_not_isLocalMin C hij
  change ∀ᶠ t in 𝓝 0, pairedDistance C i j 0 ≤ pairedDistance C i j t
  filter_upwards [hA] with t ⟨hc, _, _, hP⟩
  rw [pairedDistance_zero, ← hc.separation]
  apply (mul_le_mul_iff_right₀ hK).mp
  rw [← hmax, ← hP]
  exact B.le_K_cap N n hn (A t)

theorem extremePoint_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) :
    railImbalance C ∈ (balancePolytope (railMean C) C.h).extremePoints ℝ :=
  (balanced_of_maximal B hn hmax).extremePoint_iff_blockCondition.mpr
    (blockCondition_of_maximal B hn hmax)

end DelaunayChains.SaturatedGates
