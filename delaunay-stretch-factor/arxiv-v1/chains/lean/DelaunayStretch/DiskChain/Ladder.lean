module

public import DelaunayStretch.Basic.WeightedGraph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch

inductive Side | upper | lower
  deriving DecidableEq, Fintype

namespace Ladder
open Side

inductive Tag (n : ℕ)
  | source
  | gate (j : Fin n) (s : Side)
  | sink
  deriving DecidableEq, Fintype

inductive Edge (n : ℕ)
  | rail (i : Fin (n + 1)) (s : Side)
  | rung (j : Fin n)
  deriving DecidableEq, Fintype

variable {n : ℕ}

def tag (i : Fin (n + 2)) (s : Side) : Tag n :=
  Fin.cases .source (Fin.lastCases .sink (fun j => .gate j s)) i

@[simp] theorem tag_zero (s : Side) : tag (n := n) 0 s = .source := rfl

@[simp] theorem tag_gate (j : Fin n) (s : Side) : tag j.castSucc.succ s = .gate j s := by
  simp [tag]

@[simp] theorem tag_last (s : Side) : tag (Fin.last (n + 1)) s = .sink := by
  rw [← Fin.succ_last, tag, Fin.cases_succ, Fin.lastCases_last]

def Edge.left : Edge n → Tag n
  | .rail i s => tag i.castSucc s
  | .rung j => .gate j upper

def Edge.right : Edge n → Tag n
  | .rail i s => tag i.succ s
  | .rung j => .gate j lower

abbrev Node (n : ℕ) := Tag n ⊕ Edge n

def graph (n : ℕ) : SimpleGraph (Node n) where
  Adj
    | .inl v, .inr e | .inr e, .inl v => v = e.left ∨ v = e.right
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

variable (w : Edge n → ℝ)

def cost : Node n → Node n → ℝ
  | .inl _, .inr e | .inr e, .inl _ => w e / 2
  | _, _ => 0

theorem cost_nonneg (hw : ∀ e, 0 ≤ w e) (a b : Node n) : 0 ≤ cost w a b := by
  cases a <;> cases b <;> simp [cost] <;> exact div_nonneg (hw _) zero_le_two

def step (e : Edge n) : (graph n).Walk (.inl e.left) (.inl e.right) :=
  .cons (show (graph n).Adj (.inl e.left) (.inr e) from Or.inl rfl)
    (.cons (show (graph n).Adj (.inr e) (.inl e.right) from Or.inr rfl) .nil)

@[simp] theorem walkCost_step (e : Edge n) : walkCost (cost w) (step e) = w e := by
  simp [step, cost, add_halves]

def railSum (s : Side) : Fin (n + 2) → ℝ := Fin.partialSum fun i => w (.rail i s)

theorem railSum_last (s : Side) :
    railSum w s (Fin.last (n + 1)) = ∑ i, w (.rail i s) := by
  rw [railSum, Fin.partialSum, List.take_of_length_le, Fin.sum_ofFn]
  simp

theorem exists_pure_walk (s : Side) (i : Fin (n + 2)) :
    ∃ p : (graph n).Walk (.inl .source) (.inl (tag i s)), walkCost (cost w) p = railSum w s i := by
  induction i using Fin.induction with
  | zero => exact ⟨.nil, by simp [railSum]⟩
  | succ i ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p.append (step (.rail i s)), by
      erw [walkCost_append, hp, walkCost_step]; exact (Fin.partialSum_succ _ i).symm⟩

def P : ℝ := pathDist (graph n) (cost w) (.inl .source) (.inl .sink)

def Critical (e : Edge n) : Prop :=
  ∃ p : (graph n).Path (.inl .source) (.inl .sink),
    walkCost (cost w) p.val = P w ∧ Sum.inr e ∈ p.val.support

theorem exists_shortest (hw : ∀ e, 0 ≤ w e) :
    ∃ p : (graph n).Path (.inl .source) (.inl .sink), walkCost (cost w) p.val = P w := by
  apply exists_shortest_path _ (cost_nonneg w hw)
  obtain ⟨p, _⟩ := exists_pure_walk w upper (Fin.last (n + 1))
  rw [tag_last] at p
  exact ⟨p⟩

theorem P_le_railSum (hw : ∀ e, 0 ≤ w e) (s : Side) : P w ≤ railSum w s (Fin.last (n + 1)) := by
  have h := exists_pure_walk w s (Fin.last (n + 1))
  rw [tag_last] at h
  obtain ⟨p, hp⟩ := h
  exact (pathDist_le_walkCost _ (cost_nonneg w hw) p).trans_eq hp

theorem label_le_P (hw : ∀ e, 0 ≤ w e) (f : Tag n → ℝ)
    (hf : ∀ e, |f e.left - f e.right| ≤ w e) : f .sink - f .source ≤ P w := by
  let F : Node n → ℝ := Sum.elim f fun e => (f e.left + f e.right) / 2
  obtain ⟨p, hp⟩ := exists_shortest w hw
  rw [← hp]
  apply label_le_walkCost _ F _ p.val
  rintro (v | e) (v' | e') h
  · cases h
  · obtain ⟨h₁, h₂⟩ := abs_le.mp (hf e')
    obtain rfl | rfl := h <;> simp [F, cost] <;> linarith
  · obtain ⟨h₁, h₂⟩ := abs_le.mp (hf e)
    obtain rfl | rfl := h <;> simp [F, cost] <;> linarith
  · cases h

theorem P_eq_railSum (hw : ∀ e, 0 ≤ w e)
    (hend : railSum w upper (Fin.last (n + 1)) = railSum w lower (Fin.last (n + 1)))
    (hg : ∀ j : Fin n, |railSum w upper j.castSucc.succ - railSum w lower j.castSucc.succ| ≤
      w (.rung j)) : P w = railSum w upper (Fin.last (n + 1)) := by
  let f : Tag n → ℝ
    | .source => 0
    | .gate j s => railSum w s j.castSucc.succ
    | .sink => railSum w upper (Fin.last (n + 1))
  have labels (i : Fin (n + 2)) (s : Side) : f (tag i s) = railSum w s i := by
    cases i using Fin.cases with
    | zero => simp [f, railSum]
    | succ i =>
      cases i using Fin.lastCases with
      | last => rw [Fin.succ_last, tag_last]; cases s; exact rfl; exact hend
      | cast j => rw [tag_gate]
  refine le_antisymm (P_le_railSum w hw upper) ?_
  have h : ∀ e, |f e.left - f e.right| ≤ w e := by
    rintro (⟨i, s⟩ | j)
    · simp [Edge.left, Edge.right, labels, railSum, Fin.partialSum_succ, abs_of_nonneg (hw _)]
    · exact hg j
  simpa [f] using label_le_P w hw f h

end Ladder
end DelaunayStretch
