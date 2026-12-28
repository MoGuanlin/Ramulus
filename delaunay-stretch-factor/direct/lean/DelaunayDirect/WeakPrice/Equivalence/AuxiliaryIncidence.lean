module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryDevelopment
public import Mathlib.Order.Interval.Set.OrdConnected

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set RunGluing

variable {n : ℕ}

namespace RunGluing

variable {r : Fin (n + 1) → ℕ}

theorem index_eq_zero_iff (hf : 0 < r 0) (i : Fin (n + 1)) (x : Fin (r i + 1)) :
    index r i x = 0 ↔ i = 0 ∧ x = 0 := by
  constructor
  · intro h
    have hi : i = 0 := by
      by_contra hne
      have hp : 0 < i.castSucc := (Fin.zero_le i).lt_of_ne (Ne.symm hne)
      exact ((cut_pos hf hp).trans_le (index_bounds r i x).1).ne' h
    subst i
    exact ⟨rfl, (strictMono_index r 0).injective (by simpa using h)⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem index_eq_last_iff (hl : 0 < r (Fin.last n)) (i : Fin (n + 1)) (x : Fin (r i + 1)) :
    index r i x = Fin.last _ ↔ i = Fin.last _ ∧ x = Fin.last _ := by
  constructor
  · intro h
    have hi : i = Fin.last _ := by
      by_contra hne
      have hp : i.succ < Fin.last _ := Fin.succ_lt_succ_iff.mpr (i.le_last.lt_of_ne hne)
      exact ((index_bounds r i x).2.trans_lt (cut_lt_last hl hp)).ne h
    subst i
    exact ⟨rfl, (strictMono_index r _).injective (by simpa using h)⟩
  · rintro ⟨rfl, rfl⟩
    simp

end RunGluing

theorem BoundaryLists.lower_index_eq_upper_iff (B : BoundaryLists n) (i j : Fin (n + 1))
    (x : Fin (B.lowerSteps i + 1)) (y : Fin (B.upperSteps j + 1)) :
    B.lower (index B.lowerSteps i x) = B.upper (index B.upperSteps j y) ↔
      i = j ∧ ((i = 0 ∧ x = 0 ∧ y = 0) ∨
        (i = Fin.last _ ∧ x = Fin.last _ ∧ y = Fin.last _)) := by
  rw [B.meet_iff, index_eq_zero_iff B.first.1, index_eq_zero_iff B.first.2,
    index_eq_last_iff B.last.1, index_eq_last_iff B.last.2]
  grind

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

def vertexMap (i : Fin (n + 1)) : (D.cell i).Vertex → D.boundary.Vertex :=
  Function.extend (D.cell i).lower (fun x => D.boundary.lower (index D.boundary.lowerSteps i x))
    (fun k => D.boundary.upper (index D.boundary.upperSteps i (Function.invFun (D.cell i).upper k)))

@[simp] theorem vertexMap_lower (i : Fin (n + 1)) (x : Fin ((D.cell i).lowerSteps + 1)) :
    D.vertexMap i ((D.cell i).lower x) = D.boundary.lower (index D.boundary.lowerSteps i x) :=
  (D.cell i).lower_injective.extend_apply _ _ x

@[simp] theorem vertexMap_upper (i : Fin (n + 1)) (y : Fin ((D.cell i).upperSteps + 1)) :
    D.vertexMap i ((D.cell i).upper y) = D.boundary.upper (index D.boundary.upperSteps i y) := by
  by_cases h : (D.cell i).upper y ∈ range (D.cell i).lower
  · obtain ⟨x, hx⟩ := h
    rw [← hx, D.vertexMap_lower, D.boundary.lower_index_eq_upper_iff]
    have hm := ((D.cell i).meet_iff x y).mp hx
    rw [D.entry_none_iff, D.exit_none_iff] at hm
    exact ⟨rfl, hm⟩
  · rw [vertexMap, Function.extend_apply' _ _ _ h,
      Function.leftInverse_invFun (D.cell i).upper_injective y]

@[simp] theorem develop_vertexMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.develop (D.vertexMap i k) = (D.cell i).vertex k := by
  rcases (D.cell i).vertices k with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [D.vertexMap_lower, D.develop_lower]
    rfl
  · rw [D.vertexMap_upper, D.develop_upper]
    rfl

theorem vertexMap_injective (i : Fin (n + 1)) : Function.Injective (D.vertexMap i) := by
  intro k l h
  apply (D.cell i).vertex_injective
  rw [← D.develop_vertexMap, ← D.develop_vertexMap, h]

theorem mem_range_vertexMap_iff (i : Fin (n + 1)) (z : D.boundary.Vertex) :
    z ∈ range (D.vertexMap i) ↔
      (∃ x, D.boundary.lower (index D.boundary.lowerSteps i x) = z) ∨
      (∃ y, D.boundary.upper (index D.boundary.upperSteps i y) = z) := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases (D.cell i).vertices k with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact .inl ⟨x, (D.vertexMap_lower i x).symm⟩
    · exact .inr ⟨y, (D.vertexMap_upper i y).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨_, D.vertexMap_lower i x⟩
    · exact ⟨_, D.vertexMap_upper i y⟩

theorem exists_vertexMap (z : D.boundary.Vertex) : ∃ i k, D.vertexMap i k = z := by
  rcases D.boundary.vertices z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨i, u, rfl⟩ := exists_index D.boundary.lowerSteps (Nat.succ_pos n) x
    exact ⟨i, _, D.vertexMap_lower i u⟩
  · obtain ⟨i, v, rfl⟩ := exists_index D.boundary.upperSteps (Nat.succ_pos n) y
    exact ⟨i, _, D.vertexMap_upper i v⟩

theorem vertexMap_lowerStart (i : Fin (n + 1)) :
    D.vertexMap i (D.cell i).lowerStart = D.boundary.lowerCut i.castSucc := by
  rw [← (D.cell i).lower_zero, D.vertexMap_lower, index_zero]
  rfl

theorem vertexMap_entry (i : Fin (n + 1)) :
    D.vertexMap i (D.cell i).entry = D.boundary.upperCut i.castSucc := by
  rw [← (D.cell i).upper_zero, D.vertexMap_upper, index_zero]
  rfl

theorem vertexMap_exit (i : Fin (n + 1)) :
    D.vertexMap i (D.cell i).exit = D.boundary.lowerCut i.succ := by
  rw [← (D.cell i).lower_last, D.vertexMap_lower, index_last]
  rfl

theorem vertexMap_upperEnd (i : Fin (n + 1)) :
    D.vertexMap i (D.cell i).upperEnd = D.boundary.upperCut i.succ := by
  rw [← (D.cell i).upper_last, D.vertexMap_upper, index_last]
  rfl

@[simp] theorem vertexMap_source : D.vertexMap 0 (D.cell 0).entry = D.boundary.source :=
  (D.vertexMap_entry 0).trans D.boundary.upperCut_zero

@[simp] theorem vertexMap_target :
    D.vertexMap (Fin.last n) (D.cell (Fin.last n)).exit = D.boundary.target :=
  (D.vertexMap_exit _).trans D.boundary.lowerCut_last

theorem vertexMap_entry_endpoints (j : Fin n) :
    D.vertexMap j.succ (D.cell j.succ).entry = D.boundary.joinUpper j ∧
    D.vertexMap j.succ ((D.cell j.succ).entry + 1) = D.boundary.joinLower j := by
  have h : (D.cell j.succ).lowerStart = (D.cell j.succ).entry + 1 := by
    simp only [AuxiliaryCell.lowerStart, ← Fin.succ_castSucc, D.d_internal, Option.elim_some]
  rw [← h]
  exact ⟨D.vertexMap_entry _, D.vertexMap_lowerStart _⟩

theorem vertexMap_exit_endpoints (j : Fin n) :
    D.vertexMap j.castSucc (D.cell j.castSucc).exit = D.boundary.joinLower j ∧
    D.vertexMap j.castSucc ((D.cell j.castSucc).exit + 1) = D.boundary.joinUpper j := by
  have h : (D.cell j.castSucc).upperEnd = (D.cell j.castSucc).exit + 1 := by
    simp only [AuxiliaryCell.upperEnd, D.d_internal, Option.elim_some]
  rw [← h]
  exact ⟨D.vertexMap_exit _, D.vertexMap_upperEnd _⟩

theorem mem_inter_range_vertexMap_iff {i j : Fin (n + 1)} (hij : i < j) (z : D.boundary.Vertex) :
    z ∈ range (D.vertexMap i) ∩ range (D.vertexMap j) ↔
      (z = D.boundary.lowerCut j.castSucc ∧ ∀ m, i < m → m < j → (D.cell m).lowerSteps = 0) ∨
      (z = D.boundary.upperCut j.castSucc ∧ ∀ m, i < m → m < j → (D.cell m).upperSteps = 0) := by
  constructor
  · rintro ⟨hi, hj⟩
    rcases (D.mem_range_vertexMap_iff i z).mp hi with ⟨x, hx⟩ | ⟨y, hy⟩ <;>
      rcases (D.mem_range_vertexMap_iff j z).mp hj with ⟨u, hu⟩ | ⟨v, hv⟩
    · have h := D.boundary.lower_injective (hx.trans hu.symm)
      obtain ⟨_, rfl, hz⟩ := (index_eq_iff_of_lt _ hij x u).mp h
      rw [index_zero] at hu
      exact .inl ⟨hu.symm, hz⟩
    · exact (hij.ne ((D.boundary.lower_index_eq_upper_iff i j x v).mp (hx.trans hv.symm)).1).elim
    · exact (hij.ne' ((D.boundary.lower_index_eq_upper_iff j i u y).mp (hu.trans hy.symm)).1).elim
    · have h := D.boundary.upper_injective (hy.trans hv.symm)
      obtain ⟨_, rfl, hz⟩ := (index_eq_iff_of_lt _ hij y v).mp h
      rw [index_zero] at hv
      exact .inr ⟨hv.symm, hz⟩
  · have hcut := Fin.succ_le_castSucc_iff.mpr hij
    rintro (⟨rfl, hz⟩ | ⟨rfl, hz⟩)
    · refine ⟨⟨_, (D.vertexMap_exit i).trans ?_⟩, ⟨_, D.vertexMap_lowerStart j⟩⟩
      apply congrArg D.boundary.lower
      apply (RunGluing.cut_eq_iff _ hcut).mpr
      simpa only [Fin.succ_le_castSucc_iff] using hz
    · refine ⟨⟨_, (D.vertexMap_upperEnd i).trans ?_⟩, ⟨_, D.vertexMap_entry j⟩⟩
      apply congrArg D.boundary.upper
      apply (RunGluing.cut_eq_iff _ hcut).mpr
      simpa only [Fin.succ_le_castSucc_iff] using hz

theorem mem_joiningSide_of_mem_ranges {i : Fin (n + 1)} {j : Fin n} {z : D.boundary.Vertex}
    (hij : i < j.succ) (hi : z ∈ range (D.vertexMap i)) (hj : z ∈ range (D.vertexMap j.succ)) :
    z ∈ D.boundary.joiningSide j := by
  have h := (D.mem_inter_range_vertexMap_iff hij z).mp ⟨hi, hj⟩
  exact Sym2.mem_iff.mpr (h.imp And.left And.left)

theorem inter_adjacent (j : Fin n) :
    range (D.vertexMap j.castSucc) ∩ range (D.vertexMap j.succ) =
      (D.boundary.joiningSide j : Set D.boundary.Vertex) := by
  refine subset_antisymm (fun _ h => D.mem_joiningSide_of_mem_ranges j.castSucc_lt_succ h.1 h.2) ?_
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact ⟨⟨_, (D.vertexMap_exit_endpoints j).1⟩, ⟨_, (D.vertexMap_entry_endpoints j).2⟩⟩
  · exact ⟨⟨_, (D.vertexMap_exit_endpoints j).2⟩, ⟨_, (D.vertexMap_entry_endpoints j).1⟩⟩

theorem inter_previous (j : Fin n) :
    (⋃ i < j.succ, range (D.vertexMap i)) ∩ range (D.vertexMap j.succ) =
      (D.boundary.joiningSide j : Set D.boundary.Vertex) := by
  refine subset_antisymm ?_ ?_
  · rintro z ⟨hz, hj⟩
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hz
    exact D.mem_joiningSide_of_mem_ranges hi h hj
  · rw [← D.inter_adjacent]
    rintro z ⟨hi, hj⟩
    exact ⟨mem_iUnion₂_of_mem j.castSucc_lt_succ hi, hj⟩

theorem vertexMap_mem_previous_iff (j : Fin n) (k : (D.cell j.succ).Vertex) :
    D.vertexMap j.succ k ∈ ⋃ i < j.succ, range (D.vertexMap i) ↔
      k = (D.cell j.succ).entry ∨ k = (D.cell j.succ).entry + 1 := by
  have h := Set.ext_iff.mp (D.inter_previous j) (D.vertexMap j.succ k)
  have hk : D.vertexMap j.succ k ∈ range (D.vertexMap j.succ) := mem_range_self k
  rw [mem_inter_iff, and_iff_left hk, SetLike.mem_coe, BoundaryLists.joiningSide, Sym2.mem_iff,
    ← (D.vertexMap_entry_endpoints j).1, ← (D.vertexMap_entry_endpoints j).2,
    (D.vertexMap_injective _).eq_iff, (D.vertexMap_injective _).eq_iff] at h
  exact h.trans or_comm

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice
