module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedLabels

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter Set
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def projectCell (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.contractedDevelopment.boundary.Vertex := by
  classical
  exact if hk : k ∈ range D.survivingCell then
    C.contractedVertexMap hk.choose (Fin.cast (congrArg D.boundary.cellSize hk.choose_spec.symm) x)
  else
    let i := ((D.notMem_range_survivingCell_iff k).mp hk).choose
    if (C.vertex k x).im < 0 then C.contractedDevelopment.boundary.joinLower (D.blockIndex i)
    else C.contractedDevelopment.boundary.joinUpper (D.blockIndex i)

@[simp] theorem projectCell_survivingCell (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.projectCell (D.survivingCell a) x = C.contractedVertexMap a x := by
  have h : D.survivingCell a ∈ range D.survivingCell := mem_range_self a
  rw [projectCell, dite_eq_left h]
  suffices ∀ b (e : D.survivingCell b = D.survivingCell a),
      C.contractedVertexMap b (Fin.cast (congrArg D.boundary.cellSize e.symm) x) =
        C.contractedVertexMap a x from this _ h.choose_spec
  intro b e
  obtain rfl := D.survivingCell.injective e
  rfl

theorem projectCell_of_notMem {i : Fin n} (hi : i.succ ∉ range D.survivingCell)
    (x : D.boundary.CellVertex i.succ) :
    C.projectCell i.succ x = if (C.vertex i.succ x).im < 0 then
      C.contractedDevelopment.boundary.joinLower (D.blockIndex i)
    else C.contractedDevelopment.boundary.joinUpper (D.blockIndex i) := by
  have h := (D.notMem_range_survivingCell_iff i.succ).mp hi
  obtain ⟨_, he, _, _⟩ := h.choose_spec
  simp only [projectCell, dite_eq_right hi, Fin.succ_injective _ he]

theorem projectCell_exit_endpoints (j : Fin n) :
    C.projectCell j.castSucc (C.exit _) =
        C.contractedDevelopment.boundary.joinLower (D.blockIndex j) ∧
      C.projectCell j.castSucc (C.exit _ + 1) =
        C.contractedDevelopment.boundary.joinUpper (D.blockIndex j) := by
  by_cases hj : j.castSucc ∈ range D.survivingCell
  · obtain ⟨a, ha⟩ := hj
    rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
    · have he := Fin.castSucc_injective _ ((D.survivingCell_castSucc b).symm.trans ha)
      rw [← ha, ← he, D.blockIndex_blockFirst, C.projectCell_survivingCell,
        C.projectCell_survivingCell]
      exact C.contractedVertexMap_exit_endpoints b
    · exact (j.castSucc_ne_last (ha.symm.trans D.survivingCell_last)).elim
  obtain ⟨i, l, hi, hl, hu⟩ := (D.notMem_range_survivingCell_iff _).mp hj
  obtain rfl := Fin.castSucc_injective _ hl
  have hb : D.blockIndex i = D.blockIndex l :=
    D.blockMark.injective (by simpa only [D.blockMark_blockIndex] using hu)
  have he := C.exit_endpoints l
  rw [← hi] at he hj ⊢
  rw [C.projectCell_of_notMem hj, C.projectCell_of_notMem hj, hb, he.1, he.2,
    ite_eq_left (D.heights l).1, ite_eq_right (D.heights l).2.not_gt]
  exact ⟨rfl, rfl⟩

theorem projectCell_entry_endpoints (i : Fin n) :
    C.projectCell i.succ (C.entry _) =
        C.contractedDevelopment.boundary.joinUpper (D.blockIndex i) ∧
      C.projectCell i.succ (C.entry _ + 1) =
        C.contractedDevelopment.boundary.joinLower (D.blockIndex i) := by
  by_cases hi : i.succ ∈ range D.survivingCell
  · obtain ⟨a, ha⟩ := hi
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    · exact (i.succ_ne_zero (ha.symm.trans D.survivingCell_zero)).elim
    · have he := Fin.succ_injective _ ((D.survivingCell_succ b).symm.trans ha)
      rw [← ha, ← he, D.blockIndex_blockLast, C.projectCell_survivingCell,
        C.projectCell_survivingCell]
      exact C.contractedVertexMap_entry_endpoints b
  rw [C.projectCell_of_notMem hi, C.projectCell_of_notMem hi,
    (C.entry_endpoints i).1, (C.entry_endpoints i).2,
    ite_eq_right (D.heights i).2.not_gt, ite_eq_left (D.heights i).1]
  exact ⟨rfl, rfl⟩

theorem develop_projectCell (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.contractedDevelopment.develop (C.projectCell k x) = C.vertex k x := by
  by_cases hk : k ∈ range D.survivingCell
  · obtain ⟨a, rfl⟩ := hk
    rw [C.projectCell_survivingCell, C.develop_contractedVertexMap]
  obtain ⟨i, _, rfl, _, _⟩ := (D.notMem_range_survivingCell_iff k).mp hk
  rw [C.projectCell_of_notMem hk]
  rcases C.vertex_eq_endpoint_of_notMem hk x with h | h
  · rw [h, ite_eq_left (D.heights i).1, AuxiliaryDevelopment.develop_joinLower,
      C.contractedDevelopment_separator_blockIndex]
    rfl
  · rw [h, ite_eq_right (D.heights i).2.not_gt, AuxiliaryDevelopment.develop_joinUpper,
      C.contractedDevelopment_separator_blockIndex]
    rfl

theorem projectCell_step (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.projectCell k x = C.projectCell k (x + 1) ∨
      C.contractedDevelopment.boundary.H.Adj (C.projectCell k x) (C.projectCell k (x + 1)) := by
  by_cases hk : k ∈ range D.survivingCell
  · obtain ⟨a, rfl⟩ := hk
    rw [C.projectCell_survivingCell, C.projectCell_survivingCell]
    rcases (C.gap_mem _ x).1.eq_or_lt with h | h
    · exact .inl ((C.contractedVertexMap_eq_succ_iff a x).mpr h.symm)
    · right
      rw [contractedVertexMap, contractedVertexMap, C.contractIndex_add_one_of_pos _ h]
      exact C.contractedDevelopment.adj_sideMap a _
  obtain ⟨i, _, rfl, _, _⟩ := (D.notMem_range_survivingCell_iff k).mp hk
  have e := C.contractedDevelopment.boundary.adj_join (D.blockIndex i)
  rw [C.projectCell_of_notMem hk, C.projectCell_of_notMem hk]
  split_ifs
  exacts [.inl rfl, .inr e, .inr e.symm, .inl rfl]

theorem existsUnique_vertexMap_values {α : Type*} (v : ∀ k, D.boundary.CellVertex k → α)
    (h : ∀ j : Fin n,
      v j.castSucc (C.exit _) = v j.succ (C.entry _ + 1) ∧
      v j.castSucc (C.exit _ + 1) = v j.succ (C.entry _)) :
    ∃! p : D.boundary.Vertex → α, ∀ k x, p (C.vertexMap k x) = v k x := by
  let w := fun k => v k ∘ (D.cellIndex 0 k).symm
  obtain ⟨g, hg, _⟩ := (D.test 0).existsUnique_vertexMap_values w (by
    intro j
    simpa only [w, Function.comp_apply, ← C.index_exit 0, ← C.index_entry 0,
      ← D.cellIndex_add_one, OrderIso.symm_apply_apply] using h j)
  have hv (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
      g (D.boundaryIndex 0 (C.vertexMap k x)) = v k x := by
    rw [C.index_vertexMap, hg]
    exact congrArg (v k) ((D.cellIndex 0 k).symm_apply_apply x)
  refine ⟨g ∘ D.boundaryIndex 0, hv, fun p hp => ?_⟩
  funext z
  obtain ⟨k, x, rfl⟩ := C.exists_vertexMap z
  exact (hp k x).trans (hv k x).symm

theorem existsUnique_boundaryProjection :
    ∃! p : D.boundary.Vertex → C.contractedDevelopment.boundary.Vertex,
      ∀ k x, p (C.vertexMap k x) = C.projectCell k x := by
  apply C.existsUnique_vertexMap_values
  intro j
  obtain ⟨hl, hu⟩ := C.projectCell_exit_endpoints j
  obtain ⟨hu', hl'⟩ := C.projectCell_entry_endpoints j
  exact ⟨hl.trans hl'.symm, hu.trans hu'.symm⟩

def boundaryProjection : D.boundary.Vertex → C.contractedDevelopment.boundary.Vertex :=
  C.existsUnique_boundaryProjection.exists.choose

theorem boundaryProjection_vertexMap (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.boundaryProjection (C.vertexMap k x) = C.projectCell k x :=
  C.existsUnique_boundaryProjection.exists.choose_spec k x

@[simp] theorem boundaryProjection_survivingCell (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.boundaryProjection (C.vertexMap (D.survivingCell a) x) = C.contractedVertexMap a x :=
  (C.boundaryProjection_vertexMap _ x).trans (C.projectCell_survivingCell a x)

theorem sideAdmissible_pullback {g : C.contractedDevelopment.boundary.Vertex → ℝ}
    (hg : C.contractedDevelopment.boundary.SideAdmissible C.contractedDevelopment.develop g) :
    D.boundary.SideAdmissible C.develop (g ∘ C.boundaryProjection) := by
  apply (C.sideAdmissible_iff _).mpr
  intro k x
  simp only [Function.comp_apply, C.boundaryProjection_vertexMap]
  rw [abs_sub_comm]
  rcases C.projectCell_step k x with h | e
  · rw [h, sub_self, abs_zero]
    exact dist_nonneg
  · simpa only [C.develop_projectCell] using hg e

theorem d_H_boundaryProjection_le (x y : D.boundary.Vertex) :
    C.contractedDevelopment.boundary.d_H C.contractedDevelopment.develop
      (C.boundaryProjection x) (C.boundaryProjection y) ≤ D.boundary.d_H C.develop x y := by
  apply (C.contractedDevelopment.boundary.d_H_le_iff_labels _ _ _ _).mpr
  exact fun _ hg => (C.sideAdmissible_pullback hg).le_d_H x y

theorem d_H_eq_contractedDevelopment (a b : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a))
    (y : D.boundary.CellVertex (D.survivingCell b)) :
    D.boundary.d_H C.develop (C.vertexMap (D.survivingCell a) x)
        (C.vertexMap (D.survivingCell b) y) =
      C.contractedDevelopment.boundary.d_H C.contractedDevelopment.develop
        (C.contractedVertexMap a x) (C.contractedVertexMap b y) := by
  refine le_antisymm (C.d_H_le_contractedDevelopment a b x y) ?_
  simpa only [C.boundaryProjection_survivingCell] using
    C.d_H_boundaryProjection_le (C.vertexMap _ x) (C.vertexMap _ y)

theorem terminalDistance_eq_contractedDevelopment :
    D.boundary.terminalDistance C.develop =
      C.contractedDevelopment.boundary.terminalDistance C.contractedDevelopment.develop := by
  have h := C.d_H_eq_contractedDevelopment 0 (Fin.last _) (C.entry _) (C.exit _)
  rw [C.contractedVertexMap_source, C.contractedVertexMap_target,
    D.survivingCell_zero, D.survivingCell_last, C.vertexMap_source, C.vertexMap_target] at h
  exact h

theorem tendsto_distance_contractedDevelopment :
    Tendsto (fun t => (D.test t).distance) atTop
      (𝓝 (C.contractedDevelopment.boundary.terminalDistance C.contractedDevelopment.develop)) := by
  rw [← C.terminalDistance_eq_contractedDevelopment]
  exact C.tendsto_distance

theorem contractedDevelopment_terminalDistance_mem :
    C.contractedDevelopment.boundary.terminalDistance C.contractedDevelopment.develop ∈
      Icc r₀ (auxiliarySupremum M B) := by
  rw [← C.terminalDistance_eq_contractedDevelopment]
  exact C.terminalDistance_mem

end CellLimits

end DelaunayDirect.SaturatedPrice
