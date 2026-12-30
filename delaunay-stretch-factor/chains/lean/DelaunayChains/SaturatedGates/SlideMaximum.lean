import DelaunayChains.SaturatedGates.MaximizerReduction
import DelaunayChains.SaturatedGates.SlideCompetitor

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Interfaces Ladder Side

variable {n N : ℕ} {C A : DiskChain n} {l j : Fin n} {t : ℝ} {B : MaximalChainContract}

namespace SlideCompetitor

variable (h : SlideCompetitor C l j t A)
include h

theorem full_paths (hc : Balanced C) :
    railSum A.weight upper (Fin.last (n + 1)) = C.P ∧
    railSum A.weight lower (Fin.last (n + 1)) = C.P + 2 * (slideF C l j t - slideF C l j 0) := by
  constructor
  · simp only [hc.P_eq upper, railSum_last, DiskChain.weight, h.upper_rail]
  · rw [hc.P_eq lower, ← sub_eq_iff_eq_add',
      railSum_last_sub_of_eq_off_pair h.lower_of_ne, h.lower_pair_change]

theorem walkCost_change (p : (graph n).Path (.inl .source) (.inl .sink))
    {s : Side} (hs : (railPair j s).IsSubwalk p.val) :
    walkCost (cost A.weight) p.val - walkCost (cost C.weight) p.val =
      if s = upper then 0 else 2 * (slideF C l j t - slideF C l j 0) := by
  rw [walkCost_sub_of_railPair h.weight_eq p hs]
  cases s with
  | upper => simp only [DiskChain.weight, h.upper_rail, sub_self, ite_true]
  | lower => exact h.lower_pair_change

theorem walkCost_le_of_avoids (p : (graph n).Path (.inl .source) (.inl .sink))
    (hg : Sum.inr (.rung j) ∉ p.val.support) (hf : slideF C l j 0 ≤ slideF C l j t) :
    walkCost (cost C.weight) p.val ≤ walkCost (cost A.weight) p.val := by
  obtain ⟨s, hs⟩ := same_side_of_avoids p j hg
  rw [← sub_nonneg, h.walkCost_change p hs]
  split
  · exact le_rfl
  · exact mul_nonneg zero_le_two (sub_nonneg.mpr hf)

theorem P_le_of_slideF_le (p : (graph n).Path (.inl .source) (.inl .sink))
    (hp : walkCost (cost A.weight) p.val = A.P) (hg : Sum.inr (.rung j) ∉ p.val.support)
    (hf : slideF C l j 0 ≤ slideF C l j t) : C.P ≤ A.P :=
  (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p.val).trans
    ((h.walkCost_le_of_avoids p hg hf).trans_eq hp)

theorem slideF_eq_of_P_le (hm : MaximalSlackWedge B N C j) (hp : C.P ≤ A.P) :
    slideF C l j t = slideF C l j 0 := by
  have he := lower_pair_eq_of_fixed_upper B hm.count hm.maximal h.separation hp h.upper_rail
    h.lower_of_ne
  have hz := h.lower_pair_change
  rw [he, sub_self, eq_comm, mul_eq_zero_iff_left two_ne_zero] at hz
  exact sub_eq_zero.mp hz

end SlideCompetitor

theorem MaximalSlackWedge.exists_slide_localMax (h : MaximalSlackWedge B N C j)
    (hr : PositivePair C j.succ) :
    ∃ l : Fin n, l.succ = j.castSucc ∧ IsLocalMax (slideF C l j) 0 := by
  obtain ⟨l, hl, A, _, hw, ha⟩ := h.left.exists_slide_competitors hr
  refine ⟨l, hl, ?_⟩
  change ∀ᶠ t in 𝓝 0, slideF C l j t ≤ slideF C l j 0
  filter_upwards [ha, h.balanced.eventually_shortest_same_side j h.slack hw]
    with t ht ⟨p, hp, hg, _⟩
  exact le_of_not_gt fun hlt =>
    hlt.ne' (ht.slideF_eq_of_P_le h (ht.P_le_of_slideF_le p hp hg hlt.le))

theorem MaximalSlackWedge.slide_localMax (h : MaximalSlackWedge B N C j)
    (hr : PositivePair C j.succ) (hl : l.succ = j.castSucc) :
    IsLocalMax (slideF C l j) 0 := by
  obtain ⟨k, hk, hm⟩ := h.exists_slide_localMax hr
  have he := Fin.succ_injective _ (hk.trans hl.symm)
  rwa [he] at hm

theorem MaximalSlackWedge.slide_derivative_test (h : MaximalSlackWedge B N C j)
    (hr : PositivePair C j.succ) (hl : l.succ = j.castSucc) {v a : ℝ}
    (hv : HasDerivAt (slideF C l j) v 0) (ha : HasDerivAt (deriv (slideF C l j)) a 0) :
    v = 0 ∧ a ≤ 0 := by
  have hm := h.slide_localMax hr hl
  refine ⟨hm.hasDerivAt_eq_zero hv, le_of_not_gt fun hpos => ?_⟩
  rw [← ha.deriv] at hpos
  exact not_isLocalMax_of_second_pos hv.continuousAt hpos hm

end DelaunayChains.SaturatedGates
