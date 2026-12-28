module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryIncidence
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryDistance
public import Mathlib.Data.Set.Card
import DelaunayDirect.UpperDirect.TerminalCyclicAngles

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set TerminalRefinement

variable {n : ℕ} (D : AuxiliaryDevelopment n)

def sideMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) : Sym2 D.boundary.Vertex :=
  s(D.vertexMap i k, D.vertexMap i (k + 1))

theorem sideMap_lower (i : Fin (n + 1)) (x : Fin (D.cell i).lowerSteps) :
    D.sideMap i ((D.cell i).lower x.castSucc) =
      D.boundary.boundarySide (D.boundary.sideStart (.inl ⟨i, x⟩)) := by
  rw [sideMap, ← (D.cell i).lower_step, D.vertexMap_lower, D.vertexMap_lower,
    D.boundary.boundarySide_lower]

theorem sideMap_upper (i : Fin (n + 1)) (y : Fin (D.cell i).upperSteps) :
    D.sideMap i ((D.cell i).upper y.succ) =
      D.boundary.boundarySide (D.boundary.sideStart (.inr ⟨i, y⟩)) := by
  rw [sideMap, (D.cell i).upper_step, D.vertexMap_upper, D.vertexMap_upper,
    D.boundary.boundarySide_upper, Sym2.eq_swap]

theorem sideMap_exit (j : Fin n) :
    D.sideMap j.castSucc (D.cell j.castSucc).exit = D.boundary.joiningSide j := by
  obtain ⟨hl, hu⟩ := D.vertexMap_exit_endpoints j
  rw [sideMap, hl, hu, BoundaryLists.joiningSide]

theorem sideMap_entry (j : Fin n) :
    D.sideMap j.succ (D.cell j.succ).entry = D.boundary.joiningSide j := by
  obtain ⟨hu, hl⟩ := D.vertexMap_entry_endpoints j
  rw [sideMap, hu, hl, BoundaryLists.joiningSide, Sym2.eq_swap]

abbrev CellSide := Σ i, (D.cell i).Vertex

def outerCopy : D.boundary.Step → D.CellSide
  | .inl ⟨i, x⟩ => ⟨i, (D.cell i).lower x.castSucc⟩
  | .inr ⟨i, y⟩ => ⟨i, (D.cell i).upper y.succ⟩

def exitCopy (j : Fin n) : D.CellSide := ⟨j.castSucc, (D.cell j.castSucc).exit⟩

def entryCopy (j : Fin n) : D.CellSide := ⟨j.succ, (D.cell j.succ).entry⟩

theorem sideMap_outerCopy (t : D.boundary.Step) :
    D.sideMap (D.outerCopy t).1 (D.outerCopy t).2 =
      D.boundary.boundarySide (D.boundary.sideStart t) := by
  rcases t with ⟨i, x⟩ | ⟨i, y⟩
  · exact D.sideMap_lower i x
  · exact D.sideMap_upper i y

theorem cellSide_cases (a : D.CellSide) :
    (∃ t, D.outerCopy t = a) ∨ (∃ j, D.exitCopy j = a) ∨ (∃ j, D.entryCopy j = a) := by
  obtain ⟨i, k⟩ := a
  by_cases h : k ∈ range (D.cell i).sideStart
  · obtain ⟨x | y, rfl⟩ := h
    · exact .inl ⟨.inl ⟨i, x⟩, rfl⟩
    · exact .inl ⟨.inr ⟨i, y⟩, rfl⟩
  simp only [(D.cell i).mem_range_sideStart, D.entry_none_iff, D.exit_none_iff,
    not_and_or, not_or, not_not] at h
  rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact .inr (.inr ⟨j, rfl⟩)
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    exact .inr (.inl ⟨j, rfl⟩)

theorem sideMap_mem_edgeSet (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.sideMap i k ∈ D.boundary.H.edgeSet := by
  rw [D.boundary.edgeSet_H, Finset.mem_coe]
  suffices ∀ a : D.CellSide, D.sideMap a.1 a.2 ∈ D.boundary.edges from this ⟨i, k⟩
  intro a
  rcases D.cellSide_cases a with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [D.sideMap_outerCopy]
    exact D.boundary.boundarySide_mem_edges _
  · rw [exitCopy, D.sideMap_exit]
    exact D.boundary.joiningSide_mem_edges j
  · rw [entryCopy, D.sideMap_entry]
    exact D.boundary.joiningSide_mem_edges j

theorem adj_sideMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.boundary.H.Adj (D.vertexMap i k) (D.vertexMap i (k + 1)) :=
  D.sideMap_mem_edgeSet i k

theorem mem_edgeSet_iff (e : Sym2 D.boundary.Vertex) :
    e ∈ D.boundary.H.edgeSet ↔ ∃ i k, D.sideMap i k = e := by
  constructor
  · rw [D.boundary.edgeSet_H, Finset.mem_coe, D.boundary.mem_edges_iff]
    rintro (⟨z, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨t, rfl⟩ := D.boundary.sideStart.surjective z
      exact ⟨_, _, D.sideMap_outerCopy t⟩
    · exact ⟨_, _, D.sideMap_exit j⟩
  · rintro ⟨i, k, rfl⟩
    exact D.sideMap_mem_edgeSet i k

def copies (e : Sym2 D.boundary.Vertex) : Set D.CellSide :=
  {a | D.sideMap a.1 a.2 = e}

theorem copies_boundarySide (z : D.boundary.Vertex) :
    D.copies (D.boundary.boundarySide z) = {D.outerCopy (D.boundary.sideStart.symm z)} := by
  apply eq_singleton_iff_unique_mem.mpr
  constructor
  · exact (D.sideMap_outerCopy _).trans
      (congrArg D.boundary.boundarySide (D.boundary.sideStart.apply_symm_apply z))
  · intro a ha
    change D.sideMap a.1 a.2 = D.boundary.boundarySide z at ha
    rcases D.cellSide_cases a with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [D.sideMap_outerCopy] at ha
      exact congrArg D.outerCopy (D.boundary.sideStart.eq_symm_apply.mpr
        (D.boundary.boundarySide_injective (fun _ => D.three_le_size) ha))
    · exact (D.boundary.boundarySide_ne_joiningSide z j (ha.symm.trans (D.sideMap_exit j))).elim
    · exact (D.boundary.boundarySide_ne_joiningSide z j (ha.symm.trans (D.sideMap_entry j))).elim

theorem copies_joiningSide (j : Fin n) :
    D.copies (D.boundary.joiningSide j) = {D.exitCopy j, D.entryCopy j} := by
  ext a
  rw [copies, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    rcases D.cellSide_cases a with ⟨t, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [D.sideMap_outerCopy] at h
      exact (D.boundary.boundarySide_ne_joiningSide _ _ h).elim
    · rw [exitCopy, D.sideMap_exit] at h
      exact .inl (congrArg D.exitCopy (D.boundary.joiningSide_injective h))
    · rw [entryCopy, D.sideMap_entry] at h
      exact .inr (congrArg D.entryCopy (D.boundary.joiningSide_injective h))
  · rintro (rfl | rfl)
    · exact D.sideMap_exit j
    · exact D.sideMap_entry j

theorem eq_or_join_of_mem_copies {e : Sym2 D.boundary.Vertex} {a b : D.CellSide}
    (ha : a ∈ D.copies e) (hb : b ∈ D.copies e) (hab : a.1 ≤ b.1) :
    a = b ∨ ∃ j, a = D.exitCopy j ∧ b = D.entryCopy j ∧ e = D.boundary.joiningSide j := by
  have he := (D.mem_edgeSet_iff e).mpr ⟨a.1, a.2, ha⟩
  rw [D.boundary.edgeSet_H, Finset.mem_coe, D.boundary.mem_edges_iff] at he
  rcases he with ⟨z, rfl⟩ | ⟨j, rfl⟩
  · rw [D.copies_boundarySide, mem_singleton_iff] at ha hb
    exact .inl (ha.trans hb.symm)
  · rw [D.copies_joiningSide, mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨j, rfl, rfl, rfl⟩
    · exact (j.castSucc_lt_succ.not_ge hab).elim
    · exact .inl rfl

theorem sideMap_injective (i : Fin (n + 1)) : Function.Injective (D.sideMap i) := by
  intro k l h
  rcases D.eq_or_join_of_mem_copies (e := D.sideMap i l) (a := ⟨i, k⟩) (b := ⟨i, l⟩)
    h rfl le_rfl with he | ⟨j, ha, hb, _⟩
  · exact sigma_mk_injective (β := fun i => (D.cell i).Vertex) he
  · have hi : j.castSucc = i := congrArg Sigma.fst ha.symm
    exact (j.castSucc_lt_succ.ne (hi.trans (congrArg Sigma.fst hb))).elim

theorem edgeLength_sideMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.boundary.edgeLength D.develop (D.sideMap i k) =
      chord (D.cell i).radius (gap (D.cell i).θ k) := by
  rw [sideMap, BoundaryLists.edgeLength_mk, D.develop_vertexMap, D.develop_vertexMap]
  exact (D.cell i).ordered.dist_eq_chord (D.cell i).center (D.cell i).radius_pos k

theorem edgeLength_joiningSide (j : Fin n) :
    D.boundary.edgeLength D.develop (D.boundary.joiningSide j) =
      dist (D.separator j).L (D.separator j).U := by
  rw [BoundaryLists.joiningSide, BoundaryLists.edgeLength_mk,
    D.develop_joinLower, D.develop_joinUpper]

theorem separator_chords (j : Fin n) :
    chord (D.cell j.castSucc).radius (gap (D.cell j.castSucc).θ (D.cell j.castSucc).exit) =
        dist (D.separator j).L (D.separator j).U ∧
    chord (D.cell j.succ).radius (gap (D.cell j.succ).θ (D.cell j.succ).entry) =
        dist (D.separator j).L (D.separator j).U := by
  rw [← D.edgeLength_sideMap, ← D.edgeLength_sideMap, D.sideMap_exit, D.sideMap_entry,
    D.edgeLength_joiningSide]
  exact ⟨rfl, rfl⟩

theorem edgeLength_pos {e : Sym2 D.boundary.Vertex} (he : e ∈ D.boundary.H.edgeSet) :
    0 < D.boundary.edgeLength D.develop e := by
  obtain ⟨i, k, rfl⟩ := (D.mem_edgeSet_iff e).mp he
  rw [D.edgeLength_sideMap]
  exact chord_pos (D.cell i).radius_pos ((D.cell i).ordered.gap_mem k)

theorem sideAdmissible_iff (h : D.boundary.Vertex → ℝ) :
    D.boundary.SideAdmissible D.develop h ↔
      ∀ i, SideBounds (D.cell i).radius (D.cell i).θ (h ∘ D.vertexMap i) := by
  constructor
  · intro hh i k
    rw [← D.edgeLength_sideMap, abs_sub_comm]
    exact hh (D.adj_sideMap i k)
  · intro hh x y hxy
    obtain ⟨i, k, he⟩ := (D.mem_edgeSet_iff s(x, y)).mp hxy
    have hk := hh i k
    rw [← D.edgeLength_sideMap] at hk
    rw [abs_sub_comm]
    exact label_bound_of_pair D.develop (g := h) he hk

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
