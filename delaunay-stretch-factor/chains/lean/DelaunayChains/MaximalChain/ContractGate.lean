module

public import DelaunayChains.MaximalChain.EqualCrossings
public import DelaunayChains.MaximalChain.MergeWalk

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n : ℕ} (j : Fin n)

def contractGate : Tag (n + 1) → Tag n
  | .source => .source
  | .gate k s => .gate (j.predAbove k) s
  | .sink => .sink

theorem contractGate_skipGate (a : Tag n) :
    contractGate j (skipGate j.castSucc a) = a := by
  cases a <;> simp only [skipGate, contractGate, Fin.predAbove_succAbove]

theorem contractGate_entry (i : Fin (n + 1)) (s : Side) :
    contractGate j (tag (j.castSucc.succ.succAbove i).castSucc s) = tag i.castSucc s := by
  rw [← skipGate_entry, contractGate_skipGate]

theorem contractGate_exit (i : Fin (n + 1)) (s : Side) :
    contractGate j (tag (j.castSucc.succ.succAbove i).succ s) = tag i.succ s := by
  by_cases hi : i = j.castSucc
  · subst i
    rw [Fin.succAbove_succ_self, tag_gate, tag_gate, contractGate, Fin.predAbove_castSucc_self]
  · rw [← skipDisk_eq _ hi, ← skipGate_exit, contractGate_skipGate]

theorem contractGate_middle (s : Side) :
    contractGate j (tag j.castSucc.succ.castSucc s) =
      contractGate j (tag j.castSucc.succ.succ s) := by
  rw [Fin.castSucc_succ, tag_gate, ← Fin.castSucc_succ j, tag_gate, contractGate, contractGate,
    Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

theorem GateData.eraseGate_rung (k : Fin (n + 1)) (D : GateData (n + 1))
    (O : Fin (n + 2) → Disk) (i : Fin n) :
    (D.eraseGate k).weight (O ∘ k.succ.succAbove) (.rung i) =
      D.weight O (.rung (k.succAbove i)) := by
  simp only [weight, g, tag_gate, eraseGate, Function.comp_apply, skipGate]

namespace IsWeakChain

section

variable {D : GateData (n + 1)} {O : Fin (n + 2) → Disk} (h : IsWeakChain D O)
  (hc : StrictMono fun i => x (O i).center) (hx : D.gateX j.castSucc = D.gateX j.succ)
include h hc hx

theorem contract : IsWeakChain (D.eraseGate j.castSucc) (O ∘ j.castSucc.succ.succAbove) := by
  refine h.eraseGate j.castSucc ?_ ?_ ?_
  · rw [← Fin.castSucc_succ j, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]
  · intro s
    rw [← Fin.castSucc_succ j, tag_gate, ← h.pos_eq_of_gateX_eq hc j hx]
    exact (h.gate_on j.castSucc s).1
  · intro s
    rw [← Fin.castSucc_succ j, tag_gate, ← h.pos_eq_of_gateX_eq hc j hx]
    simpa only [tag_gate] using h.ordered j.castSucc.castSucc s

theorem contract_rail (i : Fin (n + 1)) (s : Side) :
    (D.eraseGate j.castSucc).rail (O ∘ j.castSucc.succ.succAbove) i s =
      D.rail O (j.castSucc.succ.succAbove i) s := by
  by_cases hi : i = j.castSucc
  · subst i
    simp only [GateData.rail, GateData.eraseGate, Function.comp_apply, skipGate_entry,
      skipGate_exit, Fin.succAbove_succ_self, Fin.succAbove_castSucc_self]
    rw [← Fin.castSucc_succ j, tag_gate, ← h.pos_eq_of_gateX_eq hc j hx, tag_gate]
  · exact D.eraseGate_rail j.castSucc O hi s

theorem exists_contract_edge (e : Edge (n + 1)) :
    ∃ q : (graph n).Walk (.inl (contractGate j e.left)) (.inl (contractGate j e.right)),
      walkCost (cost ((D.eraseGate j.castSucc).weight (O ∘ j.castSucc.succ.succAbove))) q =
        D.weight O e := by
  cases e with
  | rung k =>
    refine ⟨step (.rung (j.predAbove k)), ?_⟩
    erw [walkCost_step, GateData.eraseGate_rung]
    by_cases he : k = j.castSucc
    · rw [he, Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self,
        h.rung_eq_of_gateX_eq hc j hx]
    · rw [Fin.succAbove_predAbove he]
  | rail i s =>
    rw [Edge.left, Edge.right, GateData.weight]
    rcases Fin.eq_self_or_eq_succAbove j.castSucc.succ i with rfl | ⟨i, rfl⟩
    · rw [h.rail_zero_of_gateX_eq hc j hx, contractGate_middle]
      exact ⟨.nil, rfl⟩
    · rw [contractGate_entry, contractGate_exit, ← h.contract_rail j hc hx]
      exact ⟨step (.rail i s), walkCost_step _ _⟩

theorem exists_contract_walk {a b : Tag (n + 1)}
    (p : (graph (n + 1)).Path (.inl a) (.inl b)) :
    ∃ q : (graph n).Walk (.inl (contractGate j a)) (.inl (contractGate j b)),
      walkCost (cost ((D.eraseGate j.castSucc).weight (O ∘ j.castSucc.succ.succAbove))) q =
        walkCost (cost (D.weight O)) p.val :=
  exists_ladder_path_lift (contractGate j) (h.exists_contract_edge j hc hx) p.val p.property

theorem P_eq_contract_P :
    D.P O = (D.eraseGate j.castSucc).P (O ∘ j.castSucc.succ.succAbove) := by
  have h' := h.contract j hc hx
  apply le_antisymm
  · refine h.P_le_eraseGate_P j.castSucc (fun s => ?_) h'
    rw [h.contract_rail j hc hx, Fin.succAbove_succ_self, h.rail_zero_of_gateX_eq hc j hx, add_zero]
  · obtain ⟨p, hp⟩ := Ladder.exists_shortest _ h.weight_nonneg
    obtain ⟨q, hq⟩ := h.exists_contract_walk j hc hx p
    exact (pathDist_le_walkCost _ (cost_nonneg _ h'.weight_nonneg) q).trans_eq (hq.trans hp)

end

theorem exists_strictContacts {D : GateData n} {O : Fin (n + 1) → Disk}
    (h : IsWeakChain D O) (hc : StrictMono fun i => x (O i).center) :
    ∃ (m : ℕ) (E : GateData m) (A : Fin (m + 1) → Disk), m ≤ n ∧ IsWeakChain E A ∧
      StrictMono (fun i => x (A i).center) ∧ StrictMono (fun i => x (E.contact i)) ∧
      D.P O = E.P A := by
  induction n with
  | zero =>
    exact ⟨_, D, O, le_rfl, h, hc, h.strictMono_contacts (fun i => Fin.elim0 i), rfl⟩
  | succ n ih =>
    by_cases hg : StrictMono D.gateX
    · exact ⟨_, D, O, le_rfl, h, hc, h.strictMono_contacts hg, rfl⟩
    obtain ⟨j, hj⟩ := not_forall.mp (mt Fin.strictMono_iff_lt_succ.mpr hg)
    have hx := (h.gateX_mono j.castSucc_lt_succ.le).antisymm (le_of_not_gt hj)
    obtain ⟨m, E, A, hm, hE, hA, hs, hp⟩ :=
      ih (h.contract j hc hx) (hc.comp (Fin.strictMono_succAbove _))
    exact ⟨m, E, A, hm.trans (Nat.le_succ n), hE, hA, hs, (h.P_eq_contract_P j hc hx).trans hp⟩

end IsWeakChain
end DelaunayChains.MaximalChain
