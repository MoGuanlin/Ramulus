import DelaunayChains.SaturatedGates.BlockSums
import DelaunayChains.SaturatedGates.OppositeVariation
import DelaunayChains.SaturatedGates.OuterLengths

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

variable {n : ℕ} {C A : DiskChain n} {j : Fin n} {z : ℂ × ℂ}

structure OppositeCompetitor (C : DiskChain n) (j : Fin n) (z : ℂ × ℂ) (A : DiskChain n) : Prop where
  left : Wedge C j.castSucc upper
  right : Wedge C j.succ lower
  nonzero : z.1 ≠ 0 ∧ z.2 ≠ 0
  disk : A.disk = ((oppositeVariation C j z).aligned (C.pos .source)).disk
  pos : A.pos = ((oppositeVariation C j z).aligned (C.pos .source)).pos
  separation : A.L = dist ((oppositeVariation C j z).pos .source)
    ((oppositeVariation C j z).pos .sink)
  zeros : ∀ i s, A.rail i s = 0 ↔ C.rail i s = 0

theorem OppositeCompetitor.initial (h : OppositeCompetitor C j (1, 1) A) : A = C :=
  GateData.eq_chain_of_initial (oppositeVariation.initial h.left h.right) h.disk h.pos

namespace OppositeCompetitor

variable (h : OppositeCompetitor C j z A)
include h

theorem wedges : Wedge A j.castSucc upper ∧ Wedge A j.succ lower :=
  ⟨(wedge_iff A _ _).mpr ((h.zeros _ _).mpr h.left.zero),
    (wedge_iff A _ _).mpr ((h.zeros _ _).mpr h.right.zero)⟩

theorem left_weight (e : Edge n) (he : column e.right ≤ j.val) :
    A.weight e = ‖z.1‖ * C.weight e :=
  ((oppositeVariation.left_strip C j z).edge (Nat.zero_le _) he).aligned_weight
    (similarityAt_direct _ h.nonzero.1) h.disk h.pos

theorem right_weight (e : Edge n) (he : j.val + 2 ≤ column e.left) :
    A.weight e = ‖z.2‖ * C.weight e :=
  ((oppositeVariation.right_strip C j z).edge he (by cases e.right <;> simp [column])).aligned_weight
    (similarityAt_direct _ h.nonzero.2) h.disk h.pos

theorem prefix_cost {u v : Tag n} {q : (graph n).Walk (.inl u) (.inl v)}
    (hq : InPrefix j.castSucc.castSucc q) :
    walkCost (cost A.weight) q = ‖z.1‖ * walkCost (cost C.weight) q :=
  walkCost_eq_mul_of_support q fun e he => h.left_weight e (hq e he)

theorem suffix_cost {u v : Tag n} {r : (graph n).Walk (.inl u) (.inl v)}
    (hr : InSuffix j.succ.succ r) :
    walkCost (cost A.weight) r = ‖z.2‖ * walkCost (cost C.weight) r :=
  walkCost_eq_mul_of_support r fun e he => h.right_weight e (hr e he)

theorem outer_lengths (s : Side) :
    outerPrefix A j s = ‖z.1‖ * outerPrefix C j s ∧
    outerSuffix A j s = ‖z.2‖ * outerSuffix C j s := by
  constructor
  · simp only [outerPrefix, railSum, partialSum_eq_sum_disks, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => h.left_weight _ ?_
    rw [Edge.right, column_tag]
    exact (Finset.mem_filter.mp hi).2
  · unfold outerSuffix railSum
    rw [← sum_disks_eq_sub _ (Fin.le_last _), ← sum_disks_eq_sub _ (Fin.le_last _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => h.right_weight _ ?_
    rw [Edge.left, column_tag]
    exact (Finset.mem_filter.mp hi).2.1

theorem prefix_eq_iff {s : Side}
    {q : (graph n).Walk (.inl .source) (.inl (tag j.castSucc.castSucc s))}
    (hq : InPrefix j.castSucc.castSucc q) :
    walkCost (cost A.weight) q = outerPrefix A j s ↔
      walkCost (cost C.weight) q = outerPrefix C j s := by
  rw [h.prefix_cost hq, (h.outer_lengths s).1, mul_right_inj' (norm_ne_zero_iff.mpr h.nonzero.1)]

theorem suffix_eq_iff {s : Side}
    {r : (graph n).Walk (.inl (tag j.succ.succ s)) (.inl .sink)}
    (hr : InSuffix j.succ.succ r) :
    walkCost (cost A.weight) r = outerSuffix A j s ↔
      walkCost (cost C.weight) r = outerSuffix C j s := by
  rw [h.suffix_cost hr, (h.outer_lengths s).2, mul_right_inj' (norm_ne_zero_iff.mpr h.nonzero.2)]

theorem outerMinima (hc : Balanced C) (s : Side) :
    OuterMinima A j s (‖z.1‖ * outerPrefix C j s) (‖z.2‖ * outerSuffix C j s) := by
  have hm := hc.outerMinima j s
  constructor
  · intro q hq
    rw [h.prefix_cost hq]
    exact mul_le_mul_of_nonneg_left (hm.prefix_le q hq) (norm_nonneg _)
  · intro r hr
    rw [h.suffix_cost hr]
    exact mul_le_mul_of_nonneg_left (hm.suffix_le r hr) (norm_nonneg _)
  · obtain ⟨p, hp, hg, q, r, he, ha, hb⟩ := hm.attained
    obtain ⟨hq, hr⟩ := railPair_outer_costs (similarityAt_direct _ h.nonzero.1)
      (similarityAt_direct _ h.nonzero.2) (oppositeVariation.left_strip C j z)
      (oppositeVariation.right_strip C j z) h.disk h.pos p he
    rw [ha] at hq
    rw [hb] at hr
    exact ⟨p, hp, hg, q, r, he, hq, hr⟩

end OppositeCompetitor
end DelaunayChains.SaturatedGates
