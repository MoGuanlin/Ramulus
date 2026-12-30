module

public import DelaunayChains.MaximalChain.EraseGate
import DelaunayChains.ChainReduction.LadderComparison

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n m : ℕ}

theorem exists_ladder_path_lift {w : Edge n → ℝ} {v : Edge m → ℝ} (f : Tag n → Tag m)
    (he : ∀ e : Edge n, ∃ q : (graph m).Walk (.inl (f e.left)) (.inl (f e.right)),
      walkCost (cost v) q = w e)
    {a b : Tag n} (p : (graph n).Walk (.inl a) (.inl b)) (hp : p.IsPath) :
    ∃ q : (graph m).Walk (.inl (f a)) (.inl (f b)),
      walkCost (cost v) q = walkCost (cost w) p := by
  induction p using Ladder.walk_induction with
  | nil => exact ⟨.nil, rfl⟩
  | cons a e c ha hc p ih =>
    have hne : a ≠ c := by
      rintro rfl
      exact ((SimpleGraph.Walk.cons_isPath_iff ..).mp hp).2
        (List.mem_cons_of_mem _ p.start_mem_support)
    have lift : ∃ u : (graph m).Walk (.inl (f a)) (.inl (f c)), walkCost (cost v) u = w e := by
      obtain rfl | rfl := ha <;> obtain rfl | rfl := hc
      · exact (hne rfl).elim
      · exact he e
      · obtain ⟨u, hu⟩ := he e
        have symm (x y : Node m) : cost v x y = cost v y x := by cases x <;> cases y <;> rfl
        exact ⟨u.reverse, (walkCost_reverse _ symm u).trans hu⟩
      · exact (hne rfl).elim
    obtain ⟨u, hu⟩ := lift
    obtain ⟨q, hq⟩ := ih hp.of_cons.of_cons
    exact ⟨u.append q, by
      rw [walkCost_append, hu, hq, walkCost_cons, walkCost_cons, ← add_assoc, cost, cost,
        add_halves]⟩

section Erasure

variable (j : Fin (n + 1)) {D : GateData (n + 1)} {O : Fin (n + 2) → Disk}
  (hjoin : ∀ s, (D.eraseGate j).rail (O ∘ j.succ.succAbove) j s =
    D.rail O j.castSucc s + D.rail O j.succ s)
include hjoin

theorem GateData.exists_eraseGate_edge_lift (e : Edge n) :
    ∃ q : (graph (n + 1)).Walk (.inl (skipGate j e.left)) (.inl (skipGate j e.right)),
      walkCost (cost (D.weight O)) q = (D.eraseGate j).weight (O ∘ j.succ.succAbove) e := by
  cases e with
  | rung k =>
    simp only [Edge.left, Edge.right, weight, g, tag_gate, eraseGate, Function.comp_apply, skipGate]
    exact ⟨step (.rung (j.succAbove k)), by erw [walkCost_step, weight, g, tag_gate, tag_gate]⟩
  | rail i s =>
    rw [Edge.left, Edge.right, skipGate_entry, skipGate_exit, weight]
    by_cases hi : i = j
    · subst i
      rw [Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, hjoin]
      exact ⟨(step (.rail j.castSucc s)).append (step (.rail j.succ s)),
        by erw [walkCost_append, walkCost_step, walkCost_step]; rfl⟩
    · rw [skipDisk_eq j hi, D.eraseGate_rail j O hi]
      exact ⟨step (.rail (j.succ.succAbove i) s), walkCost_step _ _⟩

theorem GateData.exists_eraseGate_path_lift {a b : Tag n}
    (p : (graph n).Path (.inl a) (.inl b)) :
    ∃ q : (graph (n + 1)).Walk (.inl (skipGate j a)) (.inl (skipGate j b)),
      walkCost (cost (D.weight O)) q =
        walkCost (cost ((D.eraseGate j).weight (O ∘ j.succ.succAbove))) p.val :=
  exists_ladder_path_lift (skipGate j) (GateData.exists_eraseGate_edge_lift j hjoin)
    p.val p.property

theorem IsWeakChain.P_le_eraseGate_P (h : IsWeakChain D O)
    (h' : IsWeakChain (D.eraseGate j) (O ∘ j.succ.succAbove)) :
    D.P O ≤ (D.eraseGate j).P (O ∘ j.succ.succAbove) := by
  obtain ⟨p, hp⟩ := Ladder.exists_shortest _ h'.weight_nonneg
  obtain ⟨q, hq⟩ := GateData.exists_eraseGate_path_lift j hjoin p
  exact (pathDist_le_walkCost _ (cost_nonneg _ h.weight_nonneg) q).trans_eq (hq.trans hp)

omit hjoin in
theorem IsWeakChain.P_le_merge_P (h : IsWeakChain D O) (he : O j.castSucc = O j.succ) :
    D.P O ≤ (D.eraseGate j).P (O ∘ j.succ.succAbove) :=
  h.P_le_eraseGate_P j (D.eraseGate_rail_add j he) (h.merge j he)

end Erasure

theorem IsWeakChain.exists_strictCenters {D : GateData n} {O : Fin (n + 1) → Disk}
    (h : IsWeakChain D O) :
    ∃ (m : ℕ) (E : GateData m) (A : Fin (m + 1) → Disk), m ≤ n ∧ IsWeakChain E A ∧
      StrictMono (fun i => x (A i).center) ∧ D.P O ≤ E.P A := by
  induction n with
  | zero =>
    exact ⟨0, D, O, le_rfl, h, Fin.strictMono_iff_lt_succ.mpr (fun i => Fin.elim0 i), le_rfl⟩
  | succ n ih =>
    by_cases hs : StrictMono fun i => x (O i).center
    · exact ⟨_, D, O, le_rfl, h, hs, le_rfl⟩
    obtain ⟨j, hj⟩ := not_forall.mp (mt Fin.strictMono_iff_lt_succ.mpr hs)
    have he := h.disk_eq_of_centerX_eq j
      ((h.centers j.castSucc_lt_succ.le).antisymm (le_of_not_gt hj))
    obtain ⟨m, E, A, hm, hE, hA, hp⟩ := ih (h.merge j he)
    exact ⟨m, E, A, hm.trans (Nat.le_succ n), hE, hA, (h.P_le_merge_P j he).trans hp⟩

end DelaunayChains.MaximalChain
