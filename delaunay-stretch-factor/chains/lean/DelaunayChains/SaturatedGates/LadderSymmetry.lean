module

public import DelaunayChains.DiskChain

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder SimpleGraph

structure LadderSymmetry (n : ℕ) where
  onTag : Tag n → Tag n
  onEdge : Edge n → Edge n
  tag_inv : Function.Involutive onTag
  edge_inv : Function.Involutive onEdge
  incident : ∀ v e, (v = e.left ∨ v = e.right) →
    onTag v = (onEdge e).left ∨ onTag v = (onEdge e).right
  ends : (onTag .source = .source ∧ onTag .sink = .sink) ∨
    (onTag .source = .sink ∧ onTag .sink = .source)

namespace LadderSymmetry
variable {n : ℕ} (σ : LadderSymmetry n)

def hom : graph n →g graph n where
  toFun := Sum.map σ.onTag σ.onEdge
  map_rel' := by
    rintro (v | e) (v' | e') h
    · cases h
    · exact σ.incident v e' h
    · exact σ.incident v' e h
    · cases h

theorem hom_inv : Function.Involutive σ.hom := by
  rintro (v | e)
  · exact congrArg Sum.inl (σ.tag_inv v)
  · exact congrArg Sum.inr (σ.edge_inv e)

variable {w w' : Edge n → ℝ}

theorem walkCost_map (hw : ∀ e, w' (σ.onEdge e) = w e)
    {a b : Node n} (p : (graph n).Walk a b) :
    walkCost (cost w') (p.map σ.hom) = walkCost (cost w) p := by
  have step_cost (u v : Node n) : cost w' (σ.hom u) (σ.hom v) = cost w u v := by
    cases u <;> cases v <;> simp [hom, cost, hw]
  induction p with
  | nil => rfl
  | cons h p ih => rw [Walk.map_cons, walkCost_cons, walkCost_cons, step_cost, ih]

theorem map_path (hw : ∀ e, w' (σ.onEdge e) = w e)
    (p : (graph n).Path (.inl .source) (.inl .sink)) :
    ∃ q : (graph n).Path (.inl .source) (.inl .sink),
      walkCost (cost w') q.val = walkCost (cost w) p.val ∧
      ∀ e, Sum.inr (σ.onEdge e) ∈ q.val.support ↔ Sum.inr e ∈ p.val.support := by
  have mapped : ∃ q : (graph n).Path (.inl (σ.onTag .source)) (.inl (σ.onTag .sink)),
      walkCost (cost w') q.val = walkCost (cost w) p.val ∧
      ∀ e, Sum.inr (σ.onEdge e) ∈ q.val.support ↔ Sum.inr e ∈ p.val.support := by
    refine ⟨p.map σ.hom σ.hom_inv.injective, σ.walkCost_map hw p.val, fun e => ?_⟩
    change σ.hom (.inr e) ∈ (p.val.map σ.hom).support ↔ _
    rw [Walk.support_map, List.mem_map_of_injective σ.hom_inv.injective]
  rcases σ.ends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] at mapped
  · exact mapped
  · obtain ⟨q, hq, hm⟩ := mapped
    have symm (u v : Node n) : cost w' u v = cost w' v u := by cases u <;> cases v <;> rfl
    refine ⟨q.reverse, (walkCost_reverse _ symm q.val).trans hq, fun e => ?_⟩
    change _ ∈ q.val.reverse.support ↔ _
    rw [Walk.support_reverse, List.mem_reverse, hm]

variable {C D : DiskChain n}

private theorem P_le (hw : ∀ e, D.weight (σ.onEdge e) = C.weight e) : D.P ≤ C.P := by
  obtain ⟨p, hp⟩ := exists_shortest _ C.weight_nonneg
  obtain ⟨q, hq, _⟩ := σ.map_path hw p
  exact (pathDist_le_walkCost _ (cost_nonneg _ D.weight_nonneg) q.val).trans_eq (hq.trans hp)

private theorem weight_inv (hw : ∀ e, D.weight (σ.onEdge e) = C.weight e) (e : Edge n) :
    C.weight (σ.onEdge e) = D.weight e := by
  rw [← hw, σ.edge_inv]

theorem P_eq (hw : ∀ e, D.weight (σ.onEdge e) = C.weight e) : D.P = C.P :=
  le_antisymm (σ.P_le hw) (σ.P_le (σ.weight_inv hw))

private theorem critical_map (hw : ∀ e, D.weight (σ.onEdge e) = C.weight e)
    {e : Edge n} (h : Critical C.weight e) : Critical D.weight (σ.onEdge e) := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨q, hq, hm⟩ := σ.map_path hw p
  exact ⟨q, hq.trans (hp.trans (σ.P_eq hw).symm), (hm e).mpr he⟩

theorem critical_iff (hw : ∀ e, D.weight (σ.onEdge e) = C.weight e) (e : Edge n) :
    Critical D.weight (σ.onEdge e) ↔ Critical C.weight e := by
  refine ⟨fun h => ?_, σ.critical_map hw⟩
  simpa only [σ.edge_inv e] using σ.critical_map (σ.weight_inv hw) h

end LadderSymmetry
end DelaunayChains.SaturatedGates
