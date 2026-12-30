import DelaunayChains.SaturatedGates.OppositeGeometry
import DelaunayChains.SaturatedGates.OppositeStrips

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def oppositeCost (s : Side) (z : ℂ × ℂ) : ℝ :=
  ‖z.1‖ * outerPrefix C j s +
    (match s with
     | upper => oppositeRightArc C j z
     | lower => oppositeLeftArc C j z) +
    ‖z.2‖ * outerSuffix C j s

def oppositeExcess (K : ℝ) (s : Side) (z : ℂ × ℂ) : ℝ :=
  oppositeCost C j s z - K * ‖oppositeDisplacement C j z‖

namespace OppositeCompetitor

variable {C j} {z : ℂ × ℂ} {A : DiskChain n}

theorem one (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower) :
    OppositeCompetitor C j (1, 1) C := by
  refine ⟨hl, hr, ⟨one_ne_zero, one_ne_zero⟩, ?_, ?_, ?_, fun _ _ => Iff.rfl⟩ <;>
    simp only [oppositeVariation.initial hl hr, GateData.aligned, GateData.ofChain,
      realign_initial, Disk.map, AffineIsometryEquiv.coe_refl, id_eq, DiskChain.L]

variable (h : OppositeCompetitor C j z A)
include h

theorem length_eq_norm : A.L = ‖oppositeDisplacement C j z‖ := by
  rw [h.separation, oppositeVariation.source, oppositeVariation.sink,
    oppositeDisplacement_eq, norm_complexCoord_sub]

theorem left_rail : A.rail j.castSucc lower = oppositeLeftArc C j z := by
  have hl := h.wedges.1
  change A.rail j.castSucc (opposite upper) = _
  rw [hl.opposite_rail, wedgeAngle, hl.apex_eq, h.pos]
  simp only [opposite, tag_gate, GateData.aligned, oppositeVariation.middle,
    oppositeVariation.left_end]
  exact wedgeArcLength_realign _ _ _ _ _ _

theorem right_rail : A.rail j.succ upper = oppositeRightArc C j z := by
  change A.rail j.succ (opposite lower) = _
  rw [h.wedges.2.opposite_rail, wedgeAngle, h.pos]
  simp only [opposite, Fin.castSucc_succ, tag_gate, GateData.aligned,
    oppositeVariation.middle, oppositeVariation.right_end]
  exact (wedgeArcLength_realign _ _ _ _ _ _).trans (wedgeArcLength_swap _ _ _)

theorem arcs_pos : 0 < oppositeLeftArc C j z ∧ 0 < oppositeRightArc C j z := by
  rw [← h.left_rail, ← h.right_rail]
  exact ⟨h.wedges.1.pos, h.wedges.2.pos⟩

theorem cost_eq (s : Side) :
    oppositeCost C j s z = ‖z.1‖ * outerPrefix C j s +
      walkCost (cost A.weight) (railPair j s) + ‖z.2‖ * outerSuffix C j s := by
  cases s <;> simp only [oppositeCost, walkCost_railPair, DiskChain.weight,
    h.wedges.1.zero, h.wedges.2.zero, h.left_rail, h.right_rail, zero_add, add_zero]

theorem full_cost (s : Side) :
    railSum A.weight s (Fin.last (n + 1)) = oppositeCost C j s z := by
  rw [railSum_last_eq_outer A j s, (h.outer_lengths s).1, (h.outer_lengths s).2,
    h.cost_eq, walkCost_railPair]
  rfl

variable (hc : Balanced C)
include hc

theorem cost_le_of_railPair (p : (graph n).Path (.inl .source) (.inl .sink))
    {s : Side} (hs : (railPair j s).IsSubwalk p.val) :
    oppositeCost C j s z ≤ walkCost (cost A.weight) p.val := by
  obtain ⟨q, r, he⟩ := hs
  obtain ⟨hq, hr⟩ := (h.outerMinima hc s).bounds p he
  rw [he, walkCost_append, walkCost_append, h.cost_eq]
  exact add_le_add (add_le_add hq le_rfl) hr

theorem cost_attained (s : Side) :
    ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      (∀ i, Sum.inr (.rail i s) ∈ p.val.support) ∧
      (∀ k, Sum.inr (.rung k) ∉ p.val.support) ∧
      walkCost (cost A.weight) p.val = oppositeCost C j s z := by
  obtain ⟨p, hp, hg, q, r, he, hq, hr⟩ := (h.outerMinima hc s).attained
  refine ⟨p, hp, hg, ?_⟩
  rw [he, walkCost_append, walkCost_append, hq, hr, h.cost_eq]

theorem isLeast_avoiding :
    IsLeast {d | ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      Sum.inr (.rung j) ∉ p.val.support ∧ walkCost (cost A.weight) p.val = d}
      (min (oppositeCost C j upper z) (oppositeCost C j lower z)) := by
  constructor
  · obtain ⟨s, hs⟩ : ∃ s, min (oppositeCost C j upper z) (oppositeCost C j lower z) =
        oppositeCost C j s z :=
      (min_choice _ _).elim (fun e => ⟨upper, e⟩) (fun e => ⟨lower, e⟩)
    obtain ⟨p, _, hg, hp⟩ := h.cost_attained hc s
    exact ⟨p, hg j, hp.trans hs.symm⟩
  · rintro _ ⟨p, hg, rfl⟩
    obtain ⟨s, hs⟩ := same_side_of_avoids p j hg
    have hl := h.cost_le_of_railPair hc p hs
    cases s
    · exact min_le_of_left_le hl
    · exact min_le_of_right_le hl

theorem P_eq_min (p : (graph n).Path (.inl .source) (.inl .sink))
    (hp : walkCost (cost A.weight) p.val = A.P) (hg : Sum.inr (.rung j) ∉ p.val.support) :
    A.P = min (oppositeCost C j upper z) (oppositeCost C j lower z) := by
  have hm := h.isLeast_avoiding hc
  obtain ⟨q, _, he⟩ := hm.1
  exact le_antisymm ((pathDist_le_walkCost _ (cost_nonneg _ A.weight_nonneg) q.val).trans_eq he)
    (hm.2 ⟨p, hg, hp⟩)

end OppositeCompetitor

theorem Balanced.oppositeCost_initial {C : DiskChain n} {j : Fin n} (h : Balanced C)
    (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower) (s : Side) :
    oppositeCost C j s (1, 1) = C.P :=
  ((OppositeCompetitor.one hl hr).full_cost s).symm.trans (h.P_eq s).symm

end DelaunayChains.SaturatedGates
