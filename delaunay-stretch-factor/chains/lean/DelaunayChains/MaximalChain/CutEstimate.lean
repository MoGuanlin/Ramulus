module

public import DelaunayChains.MaximalChain.CircularOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side EuclideanGeometry
open scoped Real

theorem R_one : R_n 1 = π / 2 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, DiskChain.unitDiameter, le_rfl, by simp⟩, ?_⟩
  rintro _ ⟨n, A, hn, rfl⟩
  obtain rfl : n = 0 := by omega
  exact (div_le_iff₀ A.L_pos).mpr A.P_one_le

variable {n : ℕ} (p q : Fin (n + 2))

def inStrip : Edge n → Prop
  | .rail i _ => p ≤ i.castSucc ∧ i.succ ≤ q
  | .rung j => p ≤ j.castSucc.succ ∧ j.castSucc.succ ≤ q

def stripGraph : SimpleGraph (Node n) where
  Adj
    | .inl v, .inr e | .inr e, .inl v => inStrip p q e ∧ (v = e.left ∨ v = e.right)
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

def stripStep (e : Edge n) (h : inStrip p q e) :
    (stripGraph p q).Walk (.inl e.left) (.inl e.right) :=
  .cons (show (stripGraph p q).Adj (.inl e.left) (.inr e) from ⟨h, Or.inl rfl⟩)
    (.cons (show (stripGraph p q).Adj (.inr e) (.inl e.right) from ⟨h, Or.inr rfl⟩) .nil)

variable (C : DiskChain n)

@[simp] theorem stripStep_cost (e : Edge n) (h : inStrip p q e) :
    walkCost (cost C.weight) (stripStep p q e h) = C.weight e := by
  simp [stripStep, cost, add_halves]

theorem switch_walk (k : Fin (n + 2)) (hk : p ≤ k ∧ k ≤ q) (s t : Side) :
    ∃ w : (stripGraph p q).Walk (.inl (tag k s)) (.inl (tag k t)),
      walkCost (cost C.weight) w = dist (C.pos (tag k s)) (C.pos (tag k t)) := by
  cases k using Fin.cases with
  | zero => exact ⟨.nil, (dist_self _).symm⟩
  | succ k =>
    cases k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last, tag_last]
      exact ⟨.nil, (dist_self _).symm⟩
    | cast j =>
      rw [tag_gate, tag_gate]
      cases s <;> cases t
      · exact ⟨.nil, (dist_self _).symm⟩
      · exact ⟨stripStep p q (.rung j) hk, by
          erw [stripStep_cost, DiskChain.weight, DiskChain.g, tag_gate, tag_gate]⟩
      · refine ⟨(stripStep p q (.rung j) hk).reverse, ?_⟩
        have symm (a b : Node n) : cost C.weight a b = cost C.weight b a := by
          cases a <;> cases b <;> rfl
        erw [walkCost_reverse _ symm, stripStep_cost, DiskChain.weight, DiskChain.g,
          tag_gate, tag_gate, dist_comm]
      · exact ⟨.nil, (dist_self _).symm⟩

def stripDist (s t : Side) : ℝ :=
  pathDist (stripGraph p q) (cost C.weight) (.inl (tag p s)) (.inl (tag q t))

variable (i : Fin (n + 1)) (s t : Side)

theorem via_rail (r : Side) :
    stripDist i.castSucc i.succ C s t ≤
      dist (C.pos (tag i.castSucc s)) (C.pos (tag i.castSucc r)) + C.rail i r +
      dist (C.pos (tag i.succ r)) (C.pos (tag i.succ t)) := by
  obtain ⟨u, hu⟩ := switch_walk i.castSucc i.succ C _ ⟨le_rfl, i.castSucc_lt_succ.le⟩ s r
  obtain ⟨v, hv⟩ := switch_walk i.castSucc i.succ C _ ⟨i.castSucc_lt_succ.le, le_rfl⟩ r t
  let w := stripStep i.castSucc i.succ (.rail i r) ⟨le_rfl, le_rfl⟩
  refine (pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg)
    ((u.append w).append v)).trans_eq ?_
  erw [walkCost_append, walkCost_append, hu, hv, stripStep_cost]
  rfl

theorem stripDist_le_minorArc :
    stripDist i.castSucc i.succ C s t ≤ (C.disk i).radius *
      ∠ (C.pos (tag i.castSucc s)) (C.disk i).center (C.pos (tag i.succ t)) := by
  obtain ⟨h₁, h₂, hu, h₃, h₄, hl⟩ := circular_order C i
  have ha := h₁.trans h₂
  have hb := h₃.trans h₄
  have hst : entryArg C i s ≤ exitArg C i t := by
    cases s <;> cases t <;> linarith only [ha, hu, hb]
  have hts : exitArg C i t ≤ entryArg C i s + 2 * π := by
    cases s <;> cases t <;> linarith only [ha, hb, hl]
  have hangle := angle_of_lifts (C.disk i) hst hts
  rw [entry_point, exit_point] at hangle
  have hleft := chord_le_sweep (C.disk i) ha (hu.trans (hb.trans hl))
  have hright := chord_le_sweep (C.disk i) hb (by linarith only [ha, hu, hl])
  rw [entry_point, entry_point] at hleft
  rw [exit_point, exit_point] at hright
  rw [hangle, mul_min_of_nonneg _ _ (C.disk i).radius_pos.le]
  have hlow : C.rail i lower =
      (C.disk i).radius * (entryArg C i lower + 2 * π - exitArg C i lower) := by
    rw [DiskChain.rail, entryArg, exitArg]
    ring
  apply le_min
  · refine (via_rail C i s t upper).trans ?_
    change _ + (C.disk i).radius * (exitArg C i upper - entryArg C i upper) + _ ≤ _
    cases s <;> cases t <;> (try simp only [dist_self]) <;> linarith only [hleft, hright]
  · refine (via_rail C i s t lower).trans ?_
    rw [hlow, dist_comm (C.pos (tag i.castSucc s)), dist_comm (C.pos (tag i.succ lower))]
    cases s <;> cases t <;> (try simp only [dist_self]) <;> linarith only [hleft, hright]

theorem cutEstimate_one :
    stripDist i.castSucc i.succ C s t ≤
      R_n 1 * dist (C.pos (tag i.castSucc s)) (C.pos (tag i.succ t)) := by
  by_cases he : C.pos (tag i.castSucc s) = C.pos (tag i.succ t)
  · have ht : tag i.succ s = tag i.succ t := by
      have hh := tag_height C i.castSucc s
      rw [he] at hh
      cases i using Fin.lastCases with
      | last => rw [Fin.succ_last, tag_last, tag_last]
      | cast j =>
        rw [tag_gate] at hh
        cases s <;> cases t
        · rfl
        · exact ((C.straddle j).2.not_ge hh).elim
        · exact ((C.straddle j).1.not_ge (neg_nonneg.mp hh)).elim
        · rfl
    rw [← ht] at he ⊢
    have hz := (C.rail_eq_zero_iff i s).mpr he
    simpa only [← ht, hz, he, dist_self, add_zero, mul_zero] using via_rail C i s t s
  rw [R_one]
  exact (stripDist_le_minorArc C i s t).trans
    ((C.disk i).minorArc_le (C.entrance_on i s) (C.exit_on i t))

end DelaunayChains.MaximalChain
