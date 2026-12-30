import DelaunayChains.SaturatedGates.MaximizerBalance
import DelaunayChains.SaturatedGates.PairedCoordinates
import DelaunayChains.SaturatedGates.PairedRails

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ} {C A : DiskChain n} {i j : Fin (n + 1)} {t : ℝ}

namespace pairedRotation

private theorem ordered_of_pos {G : GateData n} {k : Fin (n + 1)} {s : Side}
    (hp : 0 < G.rail k s) :
    (G.disk k).arcPos s (G.pos (tag k.castSucc s)) ≤ (G.disk k).arcPos s (G.pos (tag k.succ s)) := by
  rw [GateData.rail, mul_pos_iff_of_pos_left (G.disk k).radius_pos, sub_pos] at hp
  exact hp.le

theorem eventually_competitor_of_pos (C : DiskChain n) (hij : i < j) :
    ∀ᶠ t in 𝓝 0, 0 < C.rail i upper + t → 0 < C.rail i lower - t →
      0 < C.rail j upper - t → 0 < C.rail j lower + t →
      ∃ A, PairedCompetitor C i j t A ∧ PairedRails C i j t A.rail ∧
        PositivePair A i ∧ PositivePair A j := by
  have hc := tendsto C i j
  filter_upwards [hc.eventually_aligned_order, hc.aligned.eventually_strict_order,
    eventually_rails C hij] with t ho hs hr
  intro hu hl hu' hl'
  let F := pairedRotation C i j t
  let G := F.aligned (C.pos .source)
  have hi : ∀ s, 0 < G.rail i s := by
    rintro (_ | _)
    · exact hu.trans_eq hr.left_upper.symm
    · exact hl.trans_eq hr.left_lower.symm
  have hj : ∀ s, 0 < G.rail j s := by
    rintro (_ | _)
    · exact hu'.trans_eq hr.right_upper.symm
    · exact hl'.trans_eq hr.right_lower.symm
  have hg : G.IsChain := by
    refine ⟨(incidence C t hij).aligned _, ho, fun k s => ?_⟩
    rcases eq_or_ne k i with rfl | hki
    · exact ordered_of_pos (hi s)
    rcases eq_or_ne k j with rfl | hkj
    · exact ordered_of_pos (hj s)
    rcases (show 0 ≤ C.rail k s from C.weight_nonneg (.rail k s)).eq_or_lt with hz | hp
    · have he := (transports_rail C i j t k hki hkj s).coincident hz.symm
      have he' : G.pos (tag k.castSucc s) = G.pos (tag k.succ s) :=
        congrArg (realign (C.pos .source) (F.pos .source) (F.pos .sink)) he
      rw [he']
    · exact (hs k s hp).le
  have h := PairedCompetitor.of_isChain hij hg
  exact ⟨G.toChain hg, h, h.pivot_rails hr, hi, hj⟩

theorem eventually_positive (hij : i < j) (hi : 0 < C.rail i lower) (hj : 0 < C.rail j upper) :
    ∀ᶠ t in 𝓝[>] 0, ∃ A, PairedCompetitor C i j t A ∧ PairedRails C i j t A.rail ∧
      PositivePair A i ∧ PositivePair A j := by
  filter_upwards [(eventually_competitor_of_pos C hij).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT (lt_min hi hj)] with t hc ⟨ht, hm⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hm
  exact hc (add_pos_of_nonneg_of_pos (C.weight_nonneg (.rail i upper)) ht)
    (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    (add_pos_of_nonneg_of_pos (C.weight_nonneg (.rail j lower)) ht)

theorem eventually_negative (hij : i < j) (hi : 0 < C.rail i upper) (hj : 0 < C.rail j lower) :
    ∀ᶠ t in 𝓝[<] 0, ∃ A, PairedCompetitor C i j t A ∧ PairedRails C i j t A.rail ∧
      PositivePair A i ∧ PositivePair A j := by
  filter_upwards [(eventually_competitor_of_pos C hij).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsLT (max_lt (neg_lt_zero.mpr hi) (neg_lt_zero.mpr hj))] with t hc ⟨hm, ht⟩
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hm
  exact hc (neg_lt_iff_pos_add'.mp h₁)
    (sub_pos.mpr (ht.trans_le (C.weight_nonneg (.rail i lower))))
    (sub_pos.mpr (ht.trans_le (C.weight_nonneg (.rail j upper)))) (neg_lt_iff_pos_add'.mp h₂)

end pairedRotation

namespace PairedCompetitor

variable (h : PairedCompetitor C i j t A) (hr : PairedRails C i j t A.rail)
include h hr

theorem railMean_eq : railMean A = railMean C := by
  funext k
  rw [railMean, railMean]
  rcases eq_or_ne k i with rfl | hki
  · rw [hr.left_upper, hr.left_lower]
    ring
  rcases eq_or_ne k j with rfl | hkj
  · rw [hr.right_upper, hr.right_lower]
    ring
  rw [h.rail k hki hkj, h.rail k hki hkj]

theorem railImbalance_eq :
    railImbalance A = blockPerturbation (railImbalance C) i j t := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · rw [blockPerturbation_left _ h.lt, railImbalance, railImbalance,
      hr.left_upper, hr.left_lower]
    ring
  rcases eq_or_ne k j with rfl | hkj
  · rw [blockPerturbation_right _ h.lt, railImbalance, railImbalance,
      hr.right_upper, hr.right_lower]
    ring
  rw [blockPerturbation_other _ hki hkj, railImbalance, railImbalance,
    h.rail k hki hkj, h.rail k hki hkj]

theorem balanced_iff :
    Balanced A ↔ blockPerturbation (railImbalance C) i j t ∈ balancePolytope (railMean C) C.h := by
  rw [← railImbalance_mem_iff, h.railMean_eq hr, h.h_eq, h.railImbalance_eq hr]

end PairedCompetitor

theorem exists_paired_variation (hij : i < j) (hi : PositivePair C i) (hj : PositivePair C j) :
    ∃ A : ℝ → DiskChain n, A 0 = C ∧
      (∀ e, Tendsto (fun t => (A t).weight e) (𝓝 0) (𝓝 (C.weight e))) ∧
      ∀ᶠ t in 𝓝 0, PairedCompetitor C i j t (A t) ∧ PairedRails C i j t (A t).rail := by
  obtain ⟨A, hw, ha, _⟩ := exists_paired_competitors C hij hi hj
  refine ⟨A, ha.self_of_nhds.initial, hw, ?_⟩
  filter_upwards [ha, pairedRotation.eventually_rails C hij] with t ht hr
  exact ⟨ht, ht.pivot_rails hr⟩

end DelaunayChains.SaturatedGates
