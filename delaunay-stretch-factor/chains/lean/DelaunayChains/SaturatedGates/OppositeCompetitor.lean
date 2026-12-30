import DelaunayChains.SaturatedGates.OppositeCosts
import DelaunayChains.SaturatedGates.SingleWedgeExclusion

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Interfaces Ladder Side

variable {n N : ℕ} {C : DiskChain n} {j : Fin n} {B : MaximalChainContract}

namespace MaximalSlackWedge

variable (h : MaximalSlackWedge B N C j)
include h

theorem exists_opposite_competitors :
    ∃ A : ℂ × ℂ → DiskChain n, A (1, 1) = C ∧
      (∀ e, Tendsto (fun z => (A z).weight e) (𝓝 (1, 1)) (𝓝 (C.weight e))) ∧
      ∀ᶠ z in 𝓝 (1, 1), OppositeCompetitor C j z (A z) := by
  obtain ⟨A, hw, ha⟩ := (oppositeVariation.tendsto h.left h.right).exists_aligned_chains
    (oppositeVariation.eventually_incidence h.left h.right)
    (Eventually.of_forall fun z => oppositeVariation.keepsZeros z h.left h.right)
  have hc : ∀ᶠ z in 𝓝 (1, 1), OppositeCompetitor C j z (A z) := by
    filter_upwards [ha, oppositeVariation.eventually_nonzero] with z ⟨hd, hp, _, hL, hz⟩ hn
    exact ⟨h.left, h.right, hn, hd, hp, hL, hz⟩
  exact ⟨A, hc.self_of_nhds.initial, hw, hc⟩

theorem outer_lengths_pos (s : Side) :
    0 < outerPrefix C j s ∧ 0 < outerSuffix C j s := by
  obtain ⟨l, r, hl, hr⟩ := h.outer_gates
  exact SaturatedGates.outer_lengths_pos C j s hl hr

theorem exists_opposite_min :
    ∃ A : ℂ × ℂ → DiskChain n, A (1, 1) = C ∧
      (∀ e, Tendsto (fun z => (A z).weight e) (𝓝 (1, 1)) (𝓝 (C.weight e))) ∧
      ∀ᶠ z in 𝓝 (1, 1), OppositeCompetitor C j z (A z) ∧
        (A z).P = min (oppositeCost C j upper z) (oppositeCost C j lower z) ∧
        (A z).L = ‖oppositeDisplacement C j z‖ := by
  obtain ⟨A, h0, hw, ha⟩ := h.exists_opposite_competitors
  refine ⟨A, h0, hw, ?_⟩
  filter_upwards [ha, h.balanced.eventually_shortest_same_side j h.slack hw]
    with z hz ⟨p, hp, hg, _⟩
  exact ⟨hz, hz.P_eq_min h.balanced p hp hg, hz.length_eq_norm⟩

theorem oppositeExcess_initial (s : Side) :
    oppositeExcess C j (B.K_cap N) s (1, 1) = 0 := by
  rw [oppositeExcess, h.balanced.oppositeCost_initial h.left h.right, h.maximal,
    norm_oppositeDisplacement_initial, sub_self]

theorem eventually_opposite_bound :
    ∀ᶠ z in 𝓝 (1, 1), min (oppositeCost C j upper z) (oppositeCost C j lower z) -
      B.K_cap N * ‖oppositeDisplacement C j z‖ ≤ 0 := by
  obtain ⟨A, _, _, ha⟩ := h.exists_opposite_min
  filter_upwards [ha] with z ⟨_, hp, hl⟩
  rw [← hp, ← hl]
  exact sub_nonpos.mpr (B.le_K_cap N n h.count (A z))

theorem eventually_not_both_excess_pos {α : Type*} {l : Filter α} {z : α → ℂ × ℂ}
    (hz : Tendsto z l (𝓝 (1, 1))) :
    ∀ᶠ t in l, ¬(0 < oppositeExcess C j (B.K_cap N) upper (z t) ∧
      0 < oppositeExcess C j (B.K_cap N) lower (z t)) := by
  filter_upwards [hz.eventually h.eventually_opposite_bound] with t ht
  rw [← lt_min_iff, oppositeExcess, oppositeExcess, min_sub_sub_right]
  exact ht.not_gt

end MaximalSlackWedge
end DelaunayChains.SaturatedGates
