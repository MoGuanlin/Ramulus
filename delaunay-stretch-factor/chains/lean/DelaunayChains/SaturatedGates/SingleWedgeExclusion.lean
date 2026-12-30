import DelaunayChains.SaturatedGates.SlideInequality
import DelaunayChains.SaturatedGates.SlideRadiusOrder

noncomputable section
namespace DelaunayChains.SaturatedGates
open Interfaces Side

variable {n N : ℕ} {C : DiskChain n} {j : Fin n} {B : MaximalChainContract}

namespace MaximalSlackWedge

variable (h : MaximalSlackWedge B N C j)
include h

theorem not_positivePair : ¬PositivePair C j.succ := by
  intro hr
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr h.left.internal.1
  obtain ⟨hs, ha⟩ := h.slide_stationary hr hl
  exact (h.left.slideF_second_pos_of_neg hl hs (h.slideRatio_neg hr)).not_ge ha

theorem right : Wedge C j.succ lower := by
  obtain ⟨s, hw⟩ := (positive_pair_or_wedge C j.succ).resolve_left h.not_positivePair
  cases s with
  | lower => exact hw
  | upper =>
    have hp := (adjacent_rails_of_maximal B h.count h.maximal j).1
    rw [h.left.zero, hw.zero, add_zero] at hp
    exact (lt_irrefl _ hp).elim

theorem outer_gates :
    ∃ l r : Fin n, l.succ = j.castSucc ∧ r.castSucc = j.succ := by
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr h.left.internal.1
  obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr h.right.internal.2
  exact ⟨l, r, hl, hr⟩

end MaximalSlackWedge

theorem oppositeWedges_of_slack (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (j : Fin n)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ) : OppositeWedges C j := by
  obtain ⟨A, k, hsym, h, _⟩ := reduce_slack_gate_of_maximal B hn hmax j hs
  have hl := h.left
  have hr := h.right
  rcases hsym with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
  · exact ⟨upper, hl, hr⟩
  · rw [reflect_wedge_iff] at hl hr
    exact ⟨lower, hl, hr⟩
  · simp only [reverseChain_wedge_iff, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] at hl hr
    exact ⟨lower, hr, hl⟩
  · simp only [reverseChain_wedge_iff, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev,
      reflect_wedge_iff] at hl hr
    exact ⟨upper, hr, hl⟩

theorem not_singleWedge_of_slack (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (j : Fin n)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ) : ¬SingleWedge C j := by
  obtain ⟨s, hl, hr⟩ := oppositeWedges_of_slack B hn hmax j hs
  rintro (⟨_, _, hp⟩ | ⟨_, hp, _⟩)
  · exact (hp (opposite s)).ne' hr.zero
  · exact (hp s).ne' hl.zero

theorem isSigned_or_opposite_wedges_of_maximal (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) :
    C.IsSigned ∨ ∃ (A : DiskChain n) (k : Fin n),
      MaximalSlackWedge B N A k ∧ Wedge A k.succ lower := by
  rcases isSigned_or_slack_wedge_of_maximal B hn hmax with hs | ⟨A, k, h, _⟩
  · exact .inl hs
  · exact .inr ⟨A, k, h, h.right⟩

theorem isSigned_of_at_most_three_disks (B : MaximalChainContract) (hn : n ≤ N)
    (hmax : C.P = B.K_cap N * C.L) (hsmall : n ≤ 2) : C.IsSigned := by
  rcases isSigned_or_opposite_wedges_of_maximal B hn hmax with hs | ⟨A, k, h, _⟩
  · exact hs
  obtain ⟨l, r, hl, hr⟩ := h.outer_gates
  have hl' : l.val + 1 = k.val := congrArg Fin.val hl
  have hr' : r.val = k.val + 1 := congrArg Fin.val hr
  omega

end DelaunayChains.SaturatedGates
