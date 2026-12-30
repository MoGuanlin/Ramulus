module

public import DelaunayChains.MaximalChain.AxisReflection
public import DelaunayChains.MaximalChain.WedgePaths

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n k : ℕ}

def reflectEdge : Edge n → Edge n
  | .rail i b => .rail i (oppositeSide b)
  | .rung j => .rung j

def reflectNode : Node n → Node n
  | .inl a => .inl (reflectTag a)
  | .inr e => .inr (reflectEdge e)

theorem reflectTag_involutive : Function.Involutive (reflectTag (n := n)) := by
  rintro (_ | ⟨j, _ | _⟩ | _) <;> rfl

theorem reflectNode_involutive : Function.Involutive (reflectNode (n := n)) := by
  rintro (a | e)
  · exact congrArg Sum.inl (reflectTag_involutive a)
  · rcases e with ⟨i, _ | _⟩ | j <;> rfl

theorem reflect_incident (a : Tag n) (e : Edge n) :
    (reflectTag a = (reflectEdge e).left ∨ reflectTag a = (reflectEdge e).right) ↔
      a = e.left ∨ a = e.right := by
  have hinj := (reflectTag_involutive (n := n)).injective
  cases e with
  | rail i b =>
    simp only [reflectEdge, Edge.left, Edge.right, ← reflectTag_tag, hinj.eq_iff]
  | rung j =>
    change (reflectTag a = reflectTag (.gate j lower) ∨ reflectTag a = reflectTag (.gate j upper)) ↔ _
    rw [hinj.eq_iff, hinj.eq_iff]
    exact or_comm

def reflectionIso (n : ℕ) : graph n ≃g graph n where
  toEquiv := reflectNode_involutive.toPerm reflectNode
  map_rel_iff' := by
    rintro (a | e) (b | f)
    · exact Iff.rfl
    · exact reflect_incident a f
    · exact reflect_incident b e
    · exact Iff.rfl

variable (C : DiskChain n)

theorem reflectedChain_weight (e : Edge n) :
    (reflectedChain C).weight e = C.weight (reflectEdge e) := by
  cases e with
  | rail i b => exact reflectedChain_rail C i b
  | rung j => exact reflectedChain_g C _

theorem reflectedChain_cost (a b : Node n) :
    cost C.weight (reflectionIso n a) (reflectionIso n b) = cost (reflectedChain C).weight a b := by
  change cost C.weight (reflectNode a) (reflectNode b) = _
  cases a <;> cases b <;> simp only [cost, reflectNode, reflectedChain_weight]

theorem reflectedChain_P : (reflectedChain C).P = C.P :=
  (pathDist_iso (reflectionIso n) (reflectedChain_cost C) (.inl .source) (.inl .sink)).symm

theorem critical_of_reflected (e : Edge n) (h : Critical (reflectedChain C).weight e) :
    Critical C.weight (reflectEdge e) := by
  obtain ⟨p, hp, he⟩ := h
  let f := (reflectionIso n).toHom
  have hinj : Function.Injective f := (reflectionIso n).injective
  refine ⟨⟨p.val.map f, p.property.map hinj⟩, ?_, ?_⟩
  · exact (walkCost_map f (reflectedChain_cost C) p.val).trans (hp.trans (reflectedChain_P C))
  · change Sum.inr (reflectEdge e) ∈ (p.val.map f).support
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map_of_mem he

variable {C}

theorem critical_of_pos (i : Fin (n + 1)) (b : Side) (hn : IsNormalized C)
    (hk : n + 1 ≤ k) (hmax : C.P = R_n k) (hp : 0 < C.rail i b) :
    Critical C.weight (.rail i b) := by
  cases b with
  | lower => exact critical_lower_of_pos i hn hk hmax hp
  | upper =>
    apply critical_of_reflected C (.rail i lower)
    apply critical_lower_of_pos i (reflectedChain_isNormalized hn) hk
      ((reflectedChain_P C).trans hmax)
    rw [reflectedChain_rail]
    exact hp

theorem critical_of_maximizer (i : Fin (n + 1)) (b : Side) (hk : n + 1 ≤ k)
    (hmax : C.P = R_n k * C.L) (hp : 0 < C.rail i b) : Critical C.weight (.rail i b) := by
  have hm : (normalizedChain C).P = R_n k :=
    (normalizedChain_P C).trans ((div_eq_iff C.L_pos.ne').mpr hmax)
  have hpos : 0 < (normalizedChain C).rail i b := by
    rw [normalizedChain_rail]
    exact div_pos hp C.L_pos
  obtain ⟨p, hs, he⟩ := critical_of_pos i b (normalizedChain_isNormalized C) hk hm hpos
  refine ⟨p, (div_left_inj₀ C.L_pos.ne').mp ?_, he⟩
  rw [← normalizedChain_walkCost, ← DiskChain.P, ← normalizedChain_P]
  exact hs

end DelaunayChains.MaximalChain
