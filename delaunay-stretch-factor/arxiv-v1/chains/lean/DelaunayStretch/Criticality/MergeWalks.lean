module

public import DelaunayStretch.Criticality.MergeDisks

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder

variable {n m : ℕ}

namespace Ladder

variable (j : Fin (n + 1))

def railPair (s : Side) :
    (graph (n + 1)).Walk (.inl (tag j.castSucc.castSucc s)) (.inl (tag j.succ.succ s)) :=
  (step (.rail j.castSucc s)).append (step (.rail j.succ s))

theorem walkCost_railPair (w : Edge (n + 1) → ℝ) (s : Side) :
    walkCost (cost w) (railPair j s) = w (.rail j.castSucc s) + w (.rail j.succ s) := by
  erw [railPair, walkCost_append, walkCost_step, walkCost_step]

def mergeEdgeWalk : (e : Edge n) →
    (graph (n + 1)).Walk (.inl (skipGate j e.left)) (.inl (skipGate j e.right))
  | .rung k => step (.rung (j.succAbove k))
  | .rail i s =>
    if hi : i = j then
      (railPair j s).copy
        (by rw [Edge.left, skipGate_entrance, hi, Fin.succAbove_succ_self])
        (by rw [Edge.right, skipGate_exit, hi, Fin.succAbove_castSucc_self])
    else
      (step (.rail (j.succ.succAbove i) s)).copy
        (by rw [Edge.left, Edge.left, skipGate_entrance])
        (by rw [Edge.right, Edge.right, skipGate_exit, succAbove_castSucc_eq_succAbove_succ hi])

theorem walkCost_mergeEdgeWalk_rail (w : Edge (n + 1) → ℝ) (s : Side) :
    walkCost (cost w) (mergeEdgeWalk j (.rail j s)) =
      w (.rail j.castSucc s) + w (.rail j.succ s) := by
  rw [mergeEdgeWalk, dite_eq_left rfl, walkCost_copy, walkCost_railPair]

theorem walkCost_mergeEdgeWalk_rail_of_ne (w : Edge (n + 1) → ℝ)
    {i : Fin (n + 1)} (hi : i ≠ j) (s : Side) :
    walkCost (cost w) (mergeEdgeWalk j (.rail i s)) = w (.rail (j.succ.succAbove i) s) := by
  rw [mergeEdgeWalk, dite_eq_right hi, walkCost_copy, walkCost_step]

end Ladder

namespace DiskChain.WeakChain

section Merge

variable (W : WeakChain (n + 1)) (j : Fin (n + 1)) (he : W.disk j.castSucc = W.disk j.succ)

theorem walkCost_mergeEdgeWalk (e : Edge n) :
    walkCost (cost W.weight) (mergeEdgeWalk j e) = (W.merge j he).weight e := by
  cases e with
  | rung k => exact walkCost_step W.weight (.rung (j.succAbove k))
  | rail i s =>
    by_cases hi : i = j
    · rw [hi, walkCost_mergeEdgeWalk_rail, merge_weight_rail]
    · rw [walkCost_mergeEdgeWalk_rail_of_ne j _ hi, W.merge_weight_rail_of_ne j he hi]

theorem exists_walk_of_merge {a b : Tag n} (p : (graph n).Walk (.inl a) (.inl b)) :
    ∃ q : (graph (n + 1)).Walk (.inl (skipGate j a)) (.inl (skipGate j b)),
      walkCost (cost W.weight) q ≤ walkCost (cost (W.merge j he).weight) p :=
  exists_walk_of_edge_walks (W.merge j he).weight_nonneg (skipGate j)
    (mergeEdgeWalk j) (fun e => (W.walkCost_mergeEdgeWalk j he e).le) p

theorem P_le_merge : W.P ≤ (W.merge j he).P := by
  obtain ⟨p, hp⟩ := Ladder.exists_shortest _ (W.merge j he).weight_nonneg
  obtain ⟨q, hq⟩ := W.exists_walk_of_merge j he p.val
  exact (pathDist_le_walkCost _ (cost_nonneg _ W.weight_nonneg) q).trans (hq.trans_eq hp)

end Merge

inductive MergesTo : {n m : ℕ} → WeakChain n → WeakChain m → Prop where
  | refl {n : ℕ} (W : WeakChain n) : MergesTo W W
  | step {n m : ℕ} {W : WeakChain (n + 1)} {V : WeakChain m} (j : Fin (n + 1))
      (he : W.disk j.castSucc = W.disk j.succ) (rest : MergesTo (W.merge j he) V) :
      MergesTo W V

namespace MergesTo

variable {W : WeakChain n} {V : WeakChain m} (h : W.MergesTo V)

include h

theorem count_le : m ≤ n := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ ih => exact Nat.le_succ_of_le ih

theorem range_disk : Set.range V.disk = Set.range W.disk := by
  induction h with
  | refl => rfl
  | step j he _ ih => exact ih.trans (range_merge_disk _ j he)

theorem sum_rail (s : Side) : ∑ i, V.rail i s = ∑ i, W.rail i s := by
  induction h with
  | refl => rfl
  | step j he _ ih => exact ih.trans (sum_merge_rail _ j he s)

theorem P_le : W.P ≤ V.P := by
  induction h with
  | refl => exact le_rfl
  | step j he _ ih => exact (P_le_merge _ j he).trans ih

end MergesTo

theorem exists_mergesTo_strict (W : WeakChain n) :
    ∃ m, ∃ V : WeakChain m, W.MergesTo V ∧ StrictMono fun i => x (V.disk i).center := by
  induction n with
  | zero => exact ⟨0, W, .refl W, W.strictMono_centers_iff.mpr fun j => Fin.elim0 j⟩
  | succ n ih =>
    by_cases hd : StrictMono fun i => x (W.disk i).center
    · exact ⟨n + 1, W, .refl W, hd⟩
    simp only [W.strictMono_centers_iff, not_forall, Ne, not_not] at hd
    obtain ⟨j, he⟩ := hd
    obtain ⟨m, V, h, hV⟩ := ih (W.merge j he)
    exact ⟨m, V, .step j he h, hV⟩

end DiskChain.WeakChain
end DelaunayStretch
