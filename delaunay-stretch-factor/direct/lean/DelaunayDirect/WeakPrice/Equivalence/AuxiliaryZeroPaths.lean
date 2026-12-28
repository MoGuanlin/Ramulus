module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedPolygon
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryLimitDistance
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Set.Card

@[expose] public section

namespace DelaunayDirect.SaturatedPrice

open Set

variable {n : ℕ}

namespace BoundaryLists

variable (A : BoundaryLists n) (p : A.Vertex → ℂ) {x y z : A.Vertex}

theorem develop_eq_of_d_H_eq_zero (h : A.d_H p x y = 0) : p x = p y :=
  dist_le_zero.mp ((A.dist_le_d_H p x y).trans_eq h)

theorem d_H_eq_zero_trans (hxy : A.d_H p x y = 0) (hyz : A.d_H p y z = 0) :
    A.d_H p x z = 0 :=
  ((A.admissible_d_H p x).eq_of_d_H_eq_zero hyz).symm.trans hxy

end BoundaryLists

namespace CellLimits

variable {M B : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

theorem label_retainedStart_contractIndex {f : D.boundary.Vertex → ℝ}
    (hf : D.boundary.SideAdmissible C.develop f) (k : Fin (n + 1))
    (x : D.boundary.CellVertex k) :
    f (C.vertexMap k (C.retainedStart k (C.contractIndex k x))) = f (C.vertexMap k x) := by
  change f (C.vertexMap k (CyclicContraction.start _ (C.contractedNumbering k
    (C.contractIndex k x)))) = _
  rw [contractIndex, OrderIso.apply_symm_apply]
  exact CyclicContraction.value_start_index _ (f ∘ C.vertexMap k) (fun a ha =>
    hf.eq_of_d_H_eq_zero ((C.d_H_sideMap_eq_zero_iff k a).mpr
      ((C.notMem_positiveGaps k a).mp ha))) x

theorem d_H_vertexMap_eq_zero_iff (k : Fin (n + 1)) (x y : D.boundary.CellVertex k) :
    D.boundary.d_H C.develop (C.vertexMap k x) (C.vertexMap k y) = 0 ↔
      C.contractIndex k x = C.contractIndex k y := by
  constructor
  · intro h
    exact (C.vertex_eq_iff_contractIndex_eq k x y).mp
      (D.boundary.develop_eq_of_d_H_eq_zero C.develop h)
  · intro h
    have hf := D.boundary.admissible_d_H C.develop (C.vertexMap k x)
    rw [← C.label_retainedStart_contractIndex hf k y, ← h,
      C.label_retainedStart_contractIndex hf, D.boundary.d_H_self]

theorem d_H_eq_zero_iff_of_mem_cell {k : Fin (n + 1)} {x y : D.boundary.Vertex}
    (hx : x ∈ range (C.vertexMap k)) (hy : y ∈ range (C.vertexMap k)) :
    D.boundary.d_H C.develop x y = 0 ↔ C.develop x = C.develop y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact (C.d_H_vertexMap_eq_zero_iff k a b).trans (C.vertex_eq_iff_contractIndex_eq k a b).symm

variable {i j : Fin n}

private theorem adjacent_join_zero (hij : i.succ = j.castSucc) (hu : D.u i = D.u j) :
    D.boundary.d_H C.develop (D.boundary.joinLower i) (D.boundary.joinLower j) = 0 ∧
    D.boundary.d_H C.develop (D.boundary.joinUpper i) (D.boundary.joinUpper j) = 0 := by
  obtain ⟨eu, el⟩ := C.vertexMap_entry_endpoints i
  have hx := C.vertexMap_exit_endpoints j
  rw [← hij] at hx
  rw [C.d_H_eq_zero_iff_of_mem_cell ⟨_, el⟩ ⟨_, hx.1⟩,
    C.d_H_eq_zero_iff_of_mem_cell ⟨_, eu⟩ ⟨_, hx.2⟩,
    C.develop_joinLower, C.develop_joinLower, C.develop_joinUpper, C.develop_joinUpper]
  exact (C.u_eq_iff_endpoints_eq hij).mp hu

theorem d_H_join_eq_zero_of_u_eq (hu : D.u i = D.u j) :
    D.boundary.d_H C.develop (D.boundary.joinLower i) (D.boundary.joinLower j) = 0 ∧
    D.boundary.d_H C.develop (D.boundary.joinUpper i) (D.boundary.joinUpper j) = 0 := by
  have step (a b : Fin n) (hab : a ≤ b) (he : D.u a = D.u b) :
      D.boundary.d_H C.develop (D.boundary.joinLower a) (D.boundary.joinLower b) = 0 ∧
      D.boundary.d_H C.develop (D.boundary.joinUpper a) (D.boundary.joinUpper b) = 0 := by
    induction b using Fin.strong_induction_on with
    | _ b ih =>
      rcases hab.eq_or_lt with rfl | hlt
      · exact ⟨D.boundary.d_H_self _ _, D.boundary.d_H_self _ _⟩
      have hs := Fin.succ_le_castSucc_iff.mpr hlt
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr (a.succ_pos.trans_le hs).ne'
      have hak := Fin.succ_le_succ_iff.mp (hs.trans_eq hk.symm)
      have hkb := Fin.succ_le_castSucc_iff.mp hk.le
      have ha := D.monotone_u.eq_of_ge_of_le he hak hkb.le
      obtain ⟨hl, hu⟩ := ih k hkb hak ha.symm
      obtain ⟨hl', hu'⟩ := C.adjacent_join_zero hk (ha.trans he)
      exact ⟨D.boundary.d_H_eq_zero_trans _ hl hl', D.boundary.d_H_eq_zero_trans _ hu hu'⟩
  rcases le_total i j with hij | hji
  · exact step i j hij hu
  · rw [D.boundary.d_H_comm C.develop (D.boundary.joinLower i),
      D.boundary.d_H_comm C.develop (D.boundary.joinUpper i)]
    exact step j i hji hu.symm

theorem d_H_block_endpoints (b : Fin D.blockCount) :
    D.boundary.d_H C.develop (D.boundary.joinLower (D.blockFirst b))
      (D.boundary.joinLower (D.blockLast b)) = 0 ∧
    D.boundary.d_H C.develop (D.boundary.joinUpper (D.blockFirst b))
      (D.boundary.joinUpper (D.blockLast b)) = 0 :=
  C.d_H_join_eq_zero_of_u_eq ((D.u_blockFirst b).trans (D.u_blockLast b).symm)

theorem vertex_eq_endpoint_of_notMem (hi : i.succ ∉ range D.survivingCell)
    (x : D.boundary.CellVertex i.succ) :
    C.vertex i.succ x = D.L i ∨ C.vertex i.succ x = D.U i := by
  by_contra h
  obtain ⟨hl, hu⟩ := not_or.mp h
  obtain ⟨eu, el⟩ := C.entry_endpoints i
  apply hi
  apply (C.three_le_ncard_range_vertex_iff i.succ).mp
  exact (two_lt_ncard_iff (finite_range _)).mpr
    ⟨_, _, _, mem_range_self x, ⟨_, el⟩, ⟨_, eu⟩, hl, hu, D.ne i⟩

end CellLimits

end DelaunayDirect.SaturatedPrice
