module

public import DelaunayStretch.Criticality.RigidRails

@[expose] public noncomputable section

namespace DelaunayStretch.Ladder

inductive Symmetry
  | reflect
  | reverse

abbrev TerminalWalk (n : ℕ) := (graph n).Walk (.inl .source) (.inl .sink)

namespace Symmetry

variable {n : ℕ} (σ : Symmetry)

def index (i : Fin n) : Fin n :=
  match σ with
  | .reflect => i
  | .reverse => i.rev

@[simp] theorem reflect_index (i : Fin n) : reflect.index i = i := rfl
@[simp] theorem reverse_index (i : Fin n) : reverse.index i = i.rev := rfl

@[simp] theorem index_index (i : Fin n) : σ.index (σ.index i) = i := by
  cases σ <;> simp

@[simp] theorem index_gate (j : Fin n) :
    σ.index j.castSucc.succ = (σ.index j).castSucc.succ := by
  cases σ <;> simp [Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]

def tagPerm : Equiv.Perm (Tag n) :=
  Function.Involutive.toPerm (fun a : Tag n => match a with
    | .source => match σ with | .reflect => .source | .reverse => .sink
    | .sink => match σ with | .reflect => .sink | .reverse => .source
    | .gate j s => .gate (σ.index j) s.opposite)
    (by intro a; cases a <;> cases σ <;> simp)

@[simp] theorem reflect_source : reflect.tagPerm (Tag.source (n := n)) = .source := rfl
@[simp] theorem reflect_sink : reflect.tagPerm (Tag.sink (n := n)) = .sink := rfl
@[simp] theorem reverse_source : reverse.tagPerm (Tag.source (n := n)) = .sink := rfl
@[simp] theorem reverse_sink : reverse.tagPerm (Tag.sink (n := n)) = .source := rfl

@[simp] theorem tagPerm_gate (j : Fin n) (s : Side) :
    σ.tagPerm (.gate j s) = .gate (σ.index j) s.opposite := rfl

@[simp] theorem tagPerm_tag (k : Fin (n + 2)) (s : Side) :
    σ.tagPerm (tag k s) = tag (σ.index k) s.opposite := by
  cases k using Fin.cases with
  | zero => cases σ <;> simp
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last]; cases σ <;> simp
    | cast j => rw [tag_gate, tagPerm_gate, index_gate, tag_gate]

@[simp] theorem tagPerm_tagPerm (a : Tag n) : σ.tagPerm (σ.tagPerm a) = a :=
  σ.tagPerm.symm_apply_apply a

def edgePerm : Equiv.Perm (Edge n) :=
  Function.Involutive.toPerm (fun e : Edge n => match e with
    | .rail i s => .rail (σ.index i) s.opposite
    | .rung j => .rung (σ.index j))
    (by intro e; cases e <;> simp)

@[simp] theorem edgePerm_rail (i : Fin (n + 1)) (s : Side) :
    σ.edgePerm (.rail i s) = .rail (σ.index i) s.opposite := rfl

@[simp] theorem edgePerm_rung (j : Fin n) :
    σ.edgePerm (.rung j) = .rung (σ.index j) := rfl

@[simp] theorem edgePerm_edgePerm (e : Edge n) : σ.edgePerm (σ.edgePerm e) = e :=
  σ.edgePerm.symm_apply_apply e

theorem incidence_iff (a : Tag n) (e : Edge n) :
    σ.tagPerm a = (σ.edgePerm e).left ∨ σ.tagPerm a = (σ.edgePerm e).right ↔
      a = e.left ∨ a = e.right := by
  have h (b : Tag n) : σ.tagPerm a = b ↔ a = σ.tagPerm b :=
    σ.tagPerm.eq_symm_apply.symm
  rw [h, h]
  cases e with
  | rail i s => cases σ <;> simp [Edge.left, Edge.right, Fin.rev_succ, Fin.rev_castSucc, or_comm]
  | rung j => simp [Edge.left, Edge.right, or_comm]

def graphIso : graph n ≃g graph n where
  toEquiv := Equiv.sumCongr σ.tagPerm σ.edgePerm
  map_rel_iff' := by
    rintro (a | e) (b | f)
    · exact Iff.rfl
    · exact σ.incidence_iff a f
    · exact σ.incidence_iff b e
    · exact Iff.rfl

@[simp] theorem graphIso_inl (a : Tag n) : σ.graphIso (.inl a) = .inl (σ.tagPerm a) := rfl
@[simp] theorem graphIso_inr (e : Edge n) : σ.graphIso (.inr e) = .inr (σ.edgePerm e) := rfl

@[simp] theorem graphIso_graphIso (x : Node n) : σ.graphIso (σ.graphIso x) = x := by
  cases x <;> simp

def walk (p : TerminalWalk n) : TerminalWalk n :=
  match σ with
  | .reflect => p.map reflect.graphIso.toHom
  | .reverse => (p.map reverse.graphIso.toHom).reverse

@[simp] theorem support_reflect_walk (p : TerminalWalk n) :
    (reflect.walk p).support = p.support.map reflect.graphIso :=
  p.support_map reflect.graphIso.toHom

@[simp] theorem support_reverse_walk (p : TerminalWalk n) :
    (reverse.walk p).support = (p.support.map reverse.graphIso).reverse :=
  (p.map reverse.graphIso.toHom).support_reverse.trans
    (congrArg List.reverse (p.support_map reverse.graphIso.toHom))

@[simp] theorem walk_walk (p : TerminalWalk n) : σ.walk (σ.walk p) = p := by
  have h : Function.Involutive (σ.graphIso (n := n)) := σ.graphIso_graphIso
  apply SimpleGraph.Walk.ext_support
  cases σ <;> simpa only [support_reflect_walk, support_reverse_walk, List.map_reverse,
    List.reverse_reverse] using h.list_map p.support

theorem mem_support_walk (p : TerminalWalk n) (x : Node n) :
    σ.graphIso x ∈ (σ.walk p).support ↔ x ∈ p.support := by
  have h := List.mem_map_of_injective (a := x) (l := p.support) σ.graphIso.injective
  cases σ <;> simpa only [support_reflect_walk, support_reverse_walk, List.mem_reverse] using h

@[simp] theorem mem_usedEdges_walk (p : TerminalWalk n) (e : Edge n) :
    σ.edgePerm e ∈ usedEdges (σ.walk p) ↔ e ∈ usedEdges p := by
  rw [mem_usedEdges, mem_usedEdges]
  exact σ.mem_support_walk p (.inr e)

@[simp] theorem isPath_walk_iff (p : TerminalWalk n) : (σ.walk p).IsPath ↔ p.IsPath := by
  have hi : Function.Injective (σ.graphIso (n := n)).toHom := σ.graphIso.injective
  have h := SimpleGraph.Walk.isPath_map_iff_of_injective (p := p) hi
  cases σ with
  | reflect => exact h
  | reverse => exact (SimpleGraph.Walk.isPath_reverse_iff _).trans h

def pathPerm : Equiv.Perm (TerminalPath n) :=
  Function.Involutive.toPerm
    (fun q => ⟨σ.walk q.val, (σ.isPath_walk_iff q.val).mpr q.property⟩)
    (fun q => Subtype.ext (σ.walk_walk q.val))

@[simp] theorem pathPerm_val (q : TerminalPath n) : (σ.pathPerm q).val = σ.walk q.val := rfl

variable {w v : Edge n → ℝ}

theorem cost_graphIso (h : ∀ e, v (σ.edgePerm e) = w e) (x y : Node n) :
    cost v (σ.graphIso x) (σ.graphIso y) = cost w x y := by
  cases x <;> cases y <;> simp only [graphIso_inl, graphIso_inr, cost, h]

theorem walkCost_walk (h : ∀ e, v (σ.edgePerm e) = w e) (p : TerminalWalk n) :
    walkCost (cost v) (σ.walk p) = walkCost (cost w) p := by
  have hm := walkCost_map σ.graphIso.toHom (σ.cost_graphIso h) p
  cases σ with
  | reflect => exact hm
  | reverse => exact (walkCost_reverse _ (cost_comm v) _).trans hm

theorem P_eq (h : ∀ e, v (σ.edgePerm e) = w e) : P v = P w := by
  have hi : Function.Involutive (σ.walk (n := n)) := σ.walk_walk
  unfold P pathDist
  rw [← hi.surjective.range_comp (fun p : TerminalWalk n => walkCost (cost v) p)]
  simp only [Function.comp_def, σ.walkCost_walk h]

theorem active_iff (h : ∀ e, v (σ.edgePerm e) = w e) (q : TerminalPath n) :
    Active v (σ.pathPerm q) ↔ Active w q := by
  rw [Active, pathPerm_val, σ.walkCost_walk h, σ.P_eq h, Active]

theorem critical_iff (h : ∀ e, v (σ.edgePerm e) = w e) (e : Edge n) :
    Critical v (σ.edgePerm e) ↔ Critical w e := by
  rw [critical_iff_exists_active, critical_iff_exists_active]
  symm
  apply σ.pathPerm.exists_congr
  intro q
  rw [σ.active_iff h, pathPerm_val, mem_usedEdges_walk]

end Symmetry
end DelaunayStretch.Ladder
