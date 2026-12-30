module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPinDevelopment
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryMaximization
public import Mathlib.Topology.Order.LocalExtr

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter RunGluing SimpleGraph Topology
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n] {M B : ℕ} {r₀ δ : ℝ}

namespace AuxiliaryDevelopment.NormalizedCrossings

variable {D : AuxiliaryDevelopment n} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedCrossings u)

private theorem skip_eq {a b : Option Separator} (h : a = none ↔ b = none)
    {m : ℕ} (x : Fin (m + 1)) :
    a.elim x (fun _ => x + 1) = b.elim x (fun _ => x + 1) := by
  cases a <;> cases b <;> simp_all

theorem development_lowerStart (i : Fin (n + 1)) :
    (hu.development.cell i).lowerStart = (D.cell i).lowerStart :=
  skip_eq ((hu.development.entry_none_iff i).trans (D.entry_none_iff i).symm) (D.cell i).entry

theorem development_upperEnd (i : Fin (n + 1)) :
    (hu.development.cell i).upperEnd = (D.cell i).upperEnd :=
  skip_eq ((hu.development.exit_none_iff i).trans (D.exit_none_iff i).symm) (D.cell i).exit

theorem development_lowerSteps (i : Fin (n + 1)) :
    (hu.development.cell i).lowerSteps = (D.cell i).lowerSteps :=
  congrArg (fun x => BoundaryRun.steps x (D.cell i).exit) (hu.development_lowerStart i)

theorem development_upperSteps (i : Fin (n + 1)) :
    (hu.development.cell i).upperSteps = (D.cell i).upperSteps :=
  congrArg (fun x => BoundaryRun.steps x (D.cell i).entry) (hu.development_upperEnd i)

theorem development_boundary : hu.development.boundary = D.boundary := by
  rw [AuxiliaryDevelopment.boundary, AuxiliaryDevelopment.boundary, BoundaryLists.mk.injEq]
  exact ⟨funext hu.development_lowerSteps, funext hu.development_upperSteps⟩

theorem development_charge (M : ℕ) :
    hu.development.boundary.charge M = D.boundary.charge M :=
  congrArg (fun b => b.charge M) hu.development_boundary

def boundaryIndex : D.boundary.Vertex ≃o hu.development.boundary.Vertex :=
  Fin.castOrderIso (congrArg (fun b : BoundaryLists n => b.L + b.U) hu.development_boundary.symm)

@[simp] theorem boundaryIndex_add_one (z : D.boundary.Vertex) :
    hu.boundaryIndex (z + 1) = hu.boundaryIndex z + 1 := by
  have hs := congrArg (fun b : BoundaryLists n => b.L + b.U) hu.development_boundary
  simp only [Fin.ext_iff, Fin.coe_orderIso_apply, Fin.val_add, Fin.val_one', hs]

@[simp] theorem boundaryIndex_source :
    hu.boundaryIndex D.boundary.source = hu.development.boundary.source :=
  Fin.ext rfl

@[simp] theorem boundaryIndex_target :
    hu.boundaryIndex D.boundary.target = hu.development.boundary.target :=
  Fin.ext (congrArg BoundaryLists.L hu.development_boundary.symm)

@[simp] theorem boundaryIndex_vertexMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    hu.boundaryIndex (D.vertexMap i k) = hu.development.vertexMap i k := by
  rcases (D.cell i).vertices k with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · let x' := x.cast (congrArg Nat.succ (hu.development_lowerSteps i).symm)
    have hx : (hu.development.cell i).lower x' = (D.cell i).lower x :=
      congrArg (fun z => z + (x.val : (D.cell i).Vertex)) (hu.development_lowerStart i)
    rw [D.vertexMap_lower, ← hx, hu.development.vertexMap_lower]
    simp only [Fin.ext_iff, Fin.coe_orderIso_apply, BoundaryLists.val_lower, val_index,
      x', Fin.val_cast, hu.development_lowerSteps]
  · let y' := y.cast (congrArg Nat.succ (hu.development_upperSteps i).symm)
    have hy : (hu.development.cell i).upper y' = (D.cell i).upper y := rfl
    rw [D.vertexMap_upper, ← hy, hu.development.vertexMap_upper]
    simp only [BoundaryLists.val_upper, Fin.ext_iff, Fin.coe_orderIso_apply, val_index,
      y', Fin.val_cast, Fin.val_zero, hu.development_upperSteps, hu.development_boundary]

@[simp] theorem develop_boundaryIndex (z : D.boundary.Vertex) :
    hu.development.develop (hu.boundaryIndex z) = D.normalizedVertex u z := by
  obtain ⟨i, k, rfl⟩ := D.exists_vertexMap z
  rw [hu.boundaryIndex_vertexMap]
  exact hu.develop_vertexMap i k

theorem develop_comp_boundaryIndex :
    hu.development.develop ∘ hu.boundaryIndex = D.normalizedVertex u :=
  funext hu.develop_boundaryIndex

theorem edgeLength_map (e : Sym2 D.boundary.Vertex) :
    hu.development.boundary.edgeLength hu.development.develop (Sym2.map hu.boundaryIndex e) =
      D.boundary.edgeLength (D.normalizedVertex u) e := by
  induction e using Sym2.inductionOn with
  | _ x y => simp only [Sym2.map_mk, BoundaryLists.edgeLength_mk, hu.develop_boundaryIndex]

omit [NeZero n] in
private theorem d_H_cast {A F : BoundaryLists n} (h : A = F) (p : F.Vertex → ℂ)
    (x y : A.Vertex) :
    let e := Fin.castOrderIso (congrArg (fun b : BoundaryLists n => b.L + b.U) h)
    F.d_H p (e x) (e y) = A.d_H (p ∘ e) x y := by
  subst F
  rfl

theorem d_H_boundaryIndex (x y : D.boundary.Vertex) :
    hu.development.boundary.d_H hu.development.develop (hu.boundaryIndex x) (hu.boundaryIndex y) =
      D.boundary.d_H (D.normalizedVertex u) x y := by
  rw [← hu.develop_comp_boundaryIndex]
  exact d_H_cast hu.development_boundary.symm hu.development.develop x y

theorem development_terminalDistance :
    hu.development.boundary.terminalDistance hu.development.develop =
      D.boundary.terminalDistance (D.normalizedVertex u) := by
  simpa only [BoundaryLists.terminalDistance, hu.boundaryIndex_source, hu.boundaryIndex_target] using
    hu.d_H_boundaryIndex D.boundary.source D.boundary.target

theorem development_perimeter :
    hu.development.perimeter =
      ∑ z, D.boundary.edgeLength (D.normalizedVertex u) (D.boundary.boundarySide z) := by
  unfold AuxiliaryDevelopment.perimeter
  rw [← Equiv.sum_comp hu.boundaryIndex.toEquiv]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [← hu.edgeLength_map, BoundaryLists.boundarySide, Sym2.map_mk,
    hu.boundaryIndex_add_one, OrderIso.coe_toEquiv]

theorem development_separatorSumSq :
    hu.development.separatorSumSq =
      ∑ r, (‖D.normalizedUpper u r‖ ^ 2 + ‖D.normalizedLower u r‖ ^ 2) := by
  unfold AuxiliaryDevelopment.separatorSumSq
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hu.development_separator]
  rfl

end AuxiliaryDevelopment.NormalizedCrossings

def BoundaryLists.objective (A : BoundaryLists n) (δ : ℝ) (p : A.Vertex → ℂ) : ℝ :=
  A.terminalDistance p + δ * (∑ z, A.edgeLength p (A.boundarySide z)) +
    δ ^ 2 * ∑ r, (‖p (A.joinUpper r)‖ ^ 2 + ‖p (A.joinLower r)‖ ^ 2)

omit [NeZero n] in
@[simp] theorem AuxiliaryTest.boundary_objective (T : AuxiliaryTest n) (δ : ℝ) :
    T.boundary.objective δ T.develop = T.objective δ := by
  simp only [BoundaryLists.objective, AuxiliaryTest.objective_eq, AuxiliaryTest.distance,
    AuxiliaryDevelopment.perimeter, AuxiliaryDevelopment.separatorSumSq,
    T.develop_joinUpper, T.develop_joinLower]

namespace AuxiliaryDevelopment.NormalizedVariation

variable {D : AuxiliaryDevelopment n} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedVariation u)

theorem test_charge (M : ℕ) : hu.test.boundary.charge M = D.boundary.charge M :=
  hu.development_charge M

theorem test_distance :
    hu.test.distance = D.boundary.terminalDistance (D.normalizedVertex u) :=
  hu.development_terminalDistance

theorem test_objective (δ : ℝ) :
    hu.test.objective δ = D.boundary.objective δ (D.normalizedVertex u) := by
  rw [AuxiliaryTest.objective_eq, hu.test_distance, hu.test_toAuxiliaryDevelopment,
    hu.development_perimeter, hu.development_separatorSumSq]
  rfl

theorem test_mem_iff :
    ⟨n, hu.test⟩ ∈ thresholdFamily M B r₀ ↔
      D.boundary.charge M ≤ leastBudget M B ∧
        r₀ ≤ D.boundary.terminalDistance (D.normalizedVertex u) := by
  change hu.test.boundary.charge M ≤ leastBudget M B ∧ r₀ ≤ hu.test.distance ↔ _
  rw [hu.test_charge, hu.test_distance]

end AuxiliaryDevelopment.NormalizedVariation

namespace AuxiliaryTest

variable {T : AuxiliaryTest n}

theorem eventually_normalizedTest_mem (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (hd : r₀ < T.distance) :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), ∃ hu : T.toAuxiliaryDevelopment.NormalizedVariation u,
      ⟨n, hu.test⟩ ∈ thresholdFamily M B r₀ ∧ r₀ < hu.test.distance := by
  filter_upwards [T.eventually_normalizedVariation T.strictlyLegal,
    T.tendsto_normalizedVertex.eventually (T.eventually_lt_terminalDistance hd)] with u hu h
  exact ⟨hu, hu.test_mem_iff.mpr ⟨hT.1, h.le⟩, h.trans_eq hu.test_distance.symm⟩

theorem Maximizes.isLocalMax_normalizedObjective (hT : T.Maximizes M B r₀ δ)
    (hd : r₀ < T.distance) :
    IsLocalMax (T.boundary.objective δ ∘ T.normalizedVertex) 0 := by
  change ∀ᶠ u in 𝓝 0, T.boundary.objective δ (T.normalizedVertex u) ≤
    T.boundary.objective δ (T.normalizedVertex 0)
  rw [T.normalizedVertex_zero, T.boundary_objective]
  filter_upwards [eventually_normalizedTest_mem hT.1 hd] with u ⟨hu, hm, _⟩
  exact (hu.test_objective δ).symm.trans_le (hT.objective_le hm)

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice
