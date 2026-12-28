module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryBoundaryLists
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace DelaunayDirect.SaturatedPrice.BoundaryLists

open RunGluing

variable {n : ℕ} (B : BoundaryLists n)

abbrev Step := (Σ i, Fin (B.lowerSteps i)) ⊕ (Σ i, Fin (B.upperSteps i))

def sideStart : B.Step ≃ B.Vertex :=
  (Equiv.sumCongr (stepEquiv B.lowerSteps)
    ((stepEquiv B.upperSteps).trans Fin.revPerm)).trans finSumFinEquiv

theorem lower_endpoints (i : Fin (n + 1)) (x : Fin (B.lowerSteps i)) :
    B.sideStart (.inl ⟨i, x⟩) = B.lower (index B.lowerSteps i x.castSucc) ∧
    B.sideStart (.inl ⟨i, x⟩) + 1 = B.lower (index B.lowerSteps i x.succ) := by
  rw [index_castSucc, index_succ, lower_step, lower_castSucc]
  exact ⟨rfl, rfl⟩

theorem upper_endpoints (i : Fin (n + 1)) (y : Fin (B.upperSteps i)) :
    B.sideStart (.inr ⟨i, y⟩) = B.upper (index B.upperSteps i y.succ) ∧
    B.sideStart (.inr ⟨i, y⟩) + 1 = B.upper (index B.upperSteps i y.castSucc) := by
  rw [index_succ, index_castSucc, ← upper_step, upper_succ]
  exact ⟨rfl, rfl⟩

def boundarySide (z : B.Vertex) : Sym2 B.Vertex := s(z, z + 1)

theorem boundarySide_lower (i : Fin (n + 1)) (x : Fin (B.lowerSteps i)) :
    B.boundarySide (B.sideStart (.inl ⟨i, x⟩)) =
      s(B.lower (index B.lowerSteps i x.castSucc), B.lower (index B.lowerSteps i x.succ)) := by
  rw [boundarySide, (B.lower_endpoints i x).2, (B.lower_endpoints i x).1]

theorem boundarySide_upper (i : Fin (n + 1)) (y : Fin (B.upperSteps i)) :
    B.boundarySide (B.sideStart (.inr ⟨i, y⟩)) =
      s(B.upper (index B.upperSteps i y.castSucc), B.upper (index B.upperSteps i y.succ)) := by
  rw [boundarySide, (B.upper_endpoints i y).2, (B.upper_endpoints i y).1, Sym2.eq_swap]

def joinLower (i : Fin n) : B.Vertex := B.lowerCut i.castSucc.succ

def joinUpper (i : Fin n) : B.Vertex := B.upperCut i.castSucc.succ

def joiningSide (i : Fin n) : Sym2 B.Vertex := s(B.joinLower i, B.joinUpper i)

theorem join_order (i : Fin n) :
    B.source < B.joinLower i ∧ B.joinLower i < B.target ∧ B.target < B.joinUpper i :=
  B.internal_order i.castSucc.succ_pos i.succ.castSucc_lt_last

theorem joinLower_lt_joinUpper (i j : Fin n) : B.joinLower i < B.joinUpper j :=
  (B.join_order i).2.1.trans (B.join_order j).2.2

theorem joiningSides_nested {i j : Fin n} (h : i < j) :
    B.joinLower i ≤ B.joinLower j ∧ B.joinLower j < B.joinUpper j ∧
    B.joinUpper j ≤ B.joinUpper i ∧
      (B.joinLower i < B.joinLower j ∨ B.joinUpper j < B.joinUpper i) := by
  have hc : i.castSucc.succ < j.castSucc.succ := Fin.succ_lt_succ_iff.mpr h
  obtain ⟨hl, hu, hs⟩ := B.cut_order hc
  have rev := B.upper_lt_upper (cut_pos B.first.2 i.castSucc.succ_pos)
    (y := (B.cutPair j.castSucc.succ).2)
  refine ⟨B.strictMono_lower.monotone hl, B.joinLower_lt_joinUpper j j, ?_,
    hs.imp (fun hlt => B.strictMono_lower hlt) rev⟩
  exact hu.eq_or_lt.elim (fun e => (congrArg B.upper e).symm.le) (fun hlt => (rev hlt).le)

theorem joiningSide_injective : Function.Injective B.joiningSide := by
  intro i j h
  rcases Sym2.eq_iff.mp h with he | he
  · exact Fin.castSucc_injective _ (Fin.succ_injective _ ((B.cut_eq_iff _ _).mp he))
  · exact ((B.joinLower_lt_joinUpper i j).ne he.1).elim

theorem lower_ne_joinUpper (x : Fin (B.L + 1)) (i : Fin n) : B.lower x ≠ B.joinUpper i :=
  ((B.strictMono_lower.monotone x.le_last).trans_lt (B.join_order i).2.2).ne

theorem upper_ne_joinLower (y : Fin (B.U + 1)) (i : Fin n) : B.upper y ≠ B.joinLower i := by
  intro h
  rcases (B.meet_iff _ y).mp h.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact (B.join_order i).1.ne (B.upper_zero.symm.trans h)
  · exact (B.join_order i).2.1.ne (h.symm.trans B.upper_last)

theorem boundarySide_ne_joiningSide (z : B.Vertex) (i : Fin n) :
    B.boundarySide z ≠ B.joiningSide i := by
  obtain ⟨⟨c, x⟩ | ⟨c, y⟩, rfl⟩ := B.sideStart.surjective z
  · rw [boundarySide_lower]
    simp [joiningSide, B.lower_ne_joinUpper]
  · rw [boundarySide_upper]
    simp [joiningSide, B.upper_ne_joinLower]

theorem four_le_size (hn : 0 < n) : 4 ≤ B.L + B.U := by
  obtain ⟨ha, hb, hc⟩ := B.join_order ⟨0, hn⟩
  simp only [Fin.lt_def] at ha hb hc
  omega

theorem three_le_size (hs : n = 0 → 3 ≤ B.L + B.U) : 3 ≤ B.L + B.U := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact hs h
  · exact le_trans (by decide : 3 ≤ 4) (B.four_le_size h)

theorem boundarySide_not_isDiag (z : B.Vertex) : ¬ (B.boundarySide z).IsDiag := by
  rw [boundarySide, Sym2.mk_isDiag_iff]
  intro h
  have he : (0 : B.Vertex) = 1 := add_left_cancel ((add_zero z).trans h)
  have := Fin.zero_eq_one_iff.mp he
  have := B.L_pos
  have := B.U_pos
  omega

theorem joiningSide_not_isDiag (i : Fin n) : ¬ (B.joiningSide i).IsDiag :=
  fun h => (B.joinLower_lt_joinUpper i i).ne (Sym2.mk_isDiag_iff.mp h)

theorem boundarySide_injective (hs : n = 0 → 3 ≤ B.L + B.U) :
    Function.Injective B.boundarySide := by
  intro x y h
  rcases Sym2.eq_iff.mp h with h | ⟨rfl, he⟩
  · exact h.1
  have hm := B.three_le_size hs
  have htwo : (1 : B.Vertex) + 1 = 0 :=
    add_left_cancel ((add_assoc y 1 1).symm.trans (he.trans (add_zero y).symm))
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < B.L + B.U),
    Nat.mod_eq_of_lt hm, Fin.val_zero] at htwo
  contradiction

def edge : B.Vertex ⊕ Fin n → Sym2 B.Vertex := Sum.elim B.boundarySide B.joiningSide

theorem edge_injective (hs : n = 0 → 3 ≤ B.L + B.U) : Function.Injective B.edge :=
  (B.boundarySide_injective hs).sumElim B.joiningSide_injective B.boundarySide_ne_joiningSide

def edges : Finset (Sym2 B.Vertex) := Finset.univ.image B.edge

theorem mem_edges_iff (e : Sym2 B.Vertex) :
    e ∈ B.edges ↔ (∃ z, B.boundarySide z = e) ∨ ∃ i, B.joiningSide i = e := by
  simp [edges, edge]

@[simp] theorem boundarySide_mem_edges (z : B.Vertex) : B.boundarySide z ∈ B.edges :=
  (B.mem_edges_iff _).mpr (.inl ⟨z, rfl⟩)

@[simp] theorem joiningSide_mem_edges (i : Fin n) : B.joiningSide i ∈ B.edges :=
  (B.mem_edges_iff _).mpr (.inr ⟨i, rfl⟩)

theorem not_isDiag_of_mem_edges {e : Sym2 B.Vertex} (he : e ∈ B.edges) : ¬ e.IsDiag := by
  rcases (B.mem_edges_iff e).mp he with ⟨z, rfl⟩ | ⟨i, rfl⟩
  · exact B.boundarySide_not_isDiag z
  · exact B.joiningSide_not_isDiag i

theorem forall_edges_iff (P : Sym2 B.Vertex → Prop) :
    (∀ e ∈ B.edges, P e) ↔
      (∀ i (x : Fin (B.lowerSteps i)),
        P s(B.lower (index B.lowerSteps i x.castSucc), B.lower (index B.lowerSteps i x.succ))) ∧
      (∀ i (y : Fin (B.upperSteps i)),
        P s(B.upper (index B.upperSteps i y.castSucc), B.upper (index B.upperSteps i y.succ))) ∧
      ∀ i, P (B.joiningSide i) := by
  constructor
  · intro h
    refine ⟨fun i x => ?_, fun i y => ?_, fun i => h _ (B.joiningSide_mem_edges i)⟩
    · rw [← boundarySide_lower]
      exact h _ (B.boundarySide_mem_edges _)
    · rw [← boundarySide_upper]
      exact h _ (B.boundarySide_mem_edges _)
  · rintro ⟨hl, hu, hj⟩ e he
    rcases (B.mem_edges_iff e).mp he with ⟨z, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨⟨i, x⟩ | ⟨i, y⟩, rfl⟩ := B.sideStart.surjective z
      · rw [boundarySide_lower]
        exact hl i x
      · rw [boundarySide_upper]
        exact hu i y
    · exact hj i

theorem card_edges (hs : n = 0 → 3 ≤ B.L + B.U) : B.edges.card = B.L + B.U + n := by
  rw [edges, Finset.card_image_of_injective _ (B.edge_injective hs), Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

end DelaunayDirect.SaturatedPrice.BoundaryLists
