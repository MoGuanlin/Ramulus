module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryLimitGaps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import DelaunayDirect.UpperDirect.TerminalCyclicAngles

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter Set SimpleGraph
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

private theorem boundaryIndex_vertex (t : ℕ) (v : ∀ A : BoundaryLists n, A.Vertex) :
    D.boundaryIndex t (v D.boundary) = v (D.test t).boundary :=
  Fin.ext (congrArg (fun A => (v A).val) (D.fixed t).symm)

@[simp] theorem boundaryIndex_source (t : ℕ) :
    D.boundaryIndex t D.boundary.source = (D.test t).boundary.source :=
  D.boundaryIndex_vertex t BoundaryLists.source

@[simp] theorem boundaryIndex_target (t : ℕ) :
    D.boundaryIndex t D.boundary.target = (D.test t).boundary.target :=
  D.boundaryIndex_vertex t BoundaryLists.target

@[simp] theorem boundaryIndex_joinLower (t : ℕ) (j : Fin n) :
    D.boundaryIndex t (D.boundary.joinLower j) = (D.test t).boundary.joinLower j :=
  D.boundaryIndex_vertex t (fun A => A.joinLower j)

@[simp] theorem boundaryIndex_joinUpper (t : ℕ) (j : Fin n) :
    D.boundaryIndex t (D.boundary.joinUpper j) = (D.test t).boundary.joinUpper j :=
  D.boundaryIndex_vertex t (fun A => A.joinUpper j)

private theorem fixed_graph {A F : BoundaryLists n} (h : A = F) (x y : A.Vertex) :
    let e := Fin.castOrderIso (congrArg (fun b : BoundaryLists n => b.L + b.U) h)
    (F.H.Adj (e x) (e y) ↔ A.H.Adj x y) ∧
      ∀ p : F.Vertex → ℂ, F.d_H p (e x) (e y) = A.d_H (p ∘ e) x y := by
  subst F
  exact ⟨Iff.rfl, fun _ => rfl⟩

@[simp] theorem boundaryIndex_adj_iff (t : ℕ) (x y : D.boundary.Vertex) :
    (D.test t).boundary.H.Adj (D.boundaryIndex t x) (D.boundaryIndex t y) ↔
      D.boundary.H.Adj x y :=
  (fixed_graph (D.fixed t).symm x y).1

theorem d_H_boundaryIndex (t : ℕ) (x y : D.boundary.Vertex) :
    (D.test t).boundary.d_H (D.test t).develop (D.boundaryIndex t x) (D.boundaryIndex t y) =
      D.boundary.d_H ((D.test t).develop ∘ D.boundaryIndex t) x y :=
  (fixed_graph (D.fixed t).symm x y).2 _

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

@[simp] theorem vertexMap_source : C.vertexMap 0 (C.entry 0) = D.boundary.source := by
  apply (D.boundaryIndex 0).injective
  rw [C.index_vertexMap, C.index_entry, (D.test 0).vertexMap_source, D.boundaryIndex_source]

@[simp] theorem vertexMap_target :
    C.vertexMap (Fin.last n) (C.exit (Fin.last n)) = D.boundary.target := by
  apply (D.boundaryIndex 0).injective
  rw [C.index_vertexMap, C.index_exit, (D.test 0).vertexMap_target, D.boundaryIndex_target]

theorem vertexMap_exit_endpoints (j : Fin n) :
    C.vertexMap j.castSucc (C.exit j.castSucc) = D.boundary.joinLower j ∧
      C.vertexMap j.castSucc (C.exit j.castSucc + 1) = D.boundary.joinUpper j := by
  refine (and_congr (D.boundaryIndex 0).injective.eq_iff
    (D.boundaryIndex 0).injective.eq_iff).mp ?_
  simp only [C.index_vertexMap, D.cellIndex_add_one, C.index_exit,
    D.boundaryIndex_joinLower, D.boundaryIndex_joinUpper]
  exact (D.test 0).vertexMap_exit_endpoints j

theorem vertexMap_entry_endpoints (j : Fin n) :
    C.vertexMap j.succ (C.entry j.succ) = D.boundary.joinUpper j ∧
      C.vertexMap j.succ (C.entry j.succ + 1) = D.boundary.joinLower j := by
  refine (and_congr (D.boundaryIndex 0).injective.eq_iff
    (D.boundaryIndex 0).injective.eq_iff).mp ?_
  simp only [C.index_vertexMap, D.cellIndex_add_one, C.index_entry,
    D.boundaryIndex_joinLower, D.boundaryIndex_joinUpper]
  exact (D.test 0).vertexMap_entry_endpoints j

@[simp] theorem develop_joinLower (j : Fin n) : C.develop (D.boundary.joinLower j) = D.L j := by
  rw [← (C.vertexMap_exit_endpoints j).1]
  exact (C.exit_endpoints j).1

@[simp] theorem develop_joinUpper (j : Fin n) : C.develop (D.boundary.joinUpper j) = D.U j := by
  rw [← (C.vertexMap_exit_endpoints j).2]
  exact (C.exit_endpoints j).2

theorem adj_iff (x y : D.boundary.Vertex) :
    D.boundary.H.Adj x y ↔ ∃ i k, C.sideMap i k = s(x, y) := by
  rw [← D.boundaryIndex_adj_iff 0, ← SimpleGraph.mem_edgeSet, (D.test 0).mem_edgeSet_iff]
  constructor
  · rintro ⟨i, k, he⟩
    obtain ⟨a, rfl⟩ := (D.cellIndex 0 i).surjective k
    refine ⟨i, a, Sym2.map.injective (D.boundaryIndex 0).injective ?_⟩
    rw [C.index_sideMap, Sym2.map_mk, he]
  · rintro ⟨i, k, he⟩
    exact ⟨i, D.cellIndex 0 i k, by rw [← C.index_sideMap, he, Sym2.map_mk]⟩

theorem adj_sideMap (i : Fin (n + 1)) (k : D.boundary.CellVertex i) :
    D.boundary.H.Adj (C.vertexMap i k) (C.vertexMap i (k + 1)) :=
  (C.adj_iff _ _).mpr ⟨i, k, rfl⟩

theorem d_H_sideMap_eq_zero_iff (i : Fin (n + 1)) (k : D.boundary.CellVertex i) :
    D.boundary.d_H C.develop (C.vertexMap i k) (C.vertexMap i (k + 1)) = 0 ↔
      C.gap i k = 0 :=
  (D.boundary.d_H_eq_zero_iff_of_adj C.develop (C.adj_sideMap i k)).trans
    (C.vertex_eq_succ_iff i k)

theorem sideAdmissible_iff (h : D.boundary.Vertex → ℝ) :
    D.boundary.SideAdmissible C.develop h ↔
      ∀ i k, |h (C.vertexMap i (k + 1)) - h (C.vertexMap i k)| ≤
        dist (C.vertex i k) (C.vertex i (k + 1)) := by
  constructor
  · intro hh i k
    rw [abs_sub_comm]
    exact hh (C.adj_sideMap i k)
  · intro hh x y hxy
    obtain ⟨i, k, he⟩ := (C.adj_iff x y).mp hxy
    rw [abs_sub_comm]
    exact TerminalRefinement.label_bound_of_pair C.develop (g := h) he (hh i k)

theorem tendsto_d_H (x y : D.boundary.Vertex) :
    Tendsto (fun t => (D.test t).boundary.d_H (D.test t).develop
      (D.boundaryIndex t x) (D.boundaryIndex t y)) atTop (𝓝 (D.boundary.d_H C.develop x y)) := by
  refine (D.boundary.tendsto_d_H C.develop (q := fun t => (D.test t).develop ∘ D.boundaryIndex t)
    (fun v => C.tendsto_develop.apply_nhds v) x y).congr fun t => ?_
  exact (D.d_H_boundaryIndex t x y).symm

theorem tendsto_distance :
    Tendsto (fun t => (D.test t).distance) atTop (𝓝 (D.boundary.terminalDistance C.develop)) := by
  simpa only [AuxiliaryTest.distance, BoundaryLists.terminalDistance,
    D.boundaryIndex_source, D.boundaryIndex_target] using
    C.tendsto_d_H D.boundary.source D.boundary.target

theorem terminalDistance_mem :
    D.boundary.terminalDistance C.develop ∈ Icc r₀ (auxiliarySupremum M B) :=
  isClosed_Icc.mem_of_tendsto C.tendsto_distance (.of_forall fun t =>
    ⟨(D.mem t).2, (D.threshold.isLUB D.prices).1 ⟨_, D.mem t, rfl⟩⟩)

end CellLimits

end DelaunayDirect.SaturatedPrice
