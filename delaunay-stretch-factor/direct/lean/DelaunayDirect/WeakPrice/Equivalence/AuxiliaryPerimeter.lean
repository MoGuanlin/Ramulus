module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedTest
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

def AuxiliaryCell.perimeter {a b : Option Separator} (P : AuxiliaryCell a b) : ℝ :=
  ∑ x, dist (P.vertex x) (P.vertex (x + 1))

namespace AuxiliaryDevelopment

variable (A : AuxiliaryDevelopment n)

def perimeter : ℝ :=
  ∑ z, A.boundary.edgeLength A.develop (A.boundary.boundarySide z)

def separatorLengthSum : ℝ :=
  ∑ j, dist (A.separator j).L (A.separator j).U

theorem perimeter_nonneg : 0 ≤ A.perimeter :=
  Finset.sum_nonneg fun _ _ => A.boundary.edgeLength_nonneg A.develop _

theorem separatorSumSq_nonneg : 0 ≤ A.separatorSumSq :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem perimeter_eq_sum_runLengths :
    A.perimeter = (∑ i, A.boundary.lowerRunLength A.develop i) +
      ∑ i, A.boundary.upperRunLength A.develop i := by
  unfold perimeter
  rw [← Equiv.sum_comp A.boundary.sideStart, Fintype.sum_sum_type]
  simp only [Fintype.sum_sigma, BoundaryLists.boundarySide_lower,
    BoundaryLists.boundarySide_upper, BoundaryLists.edgeLength_mk,
    BoundaryLists.lowerRunLength, BoundaryLists.upperRunLength]

theorem sum_sideMap {α : Type*} [AddCommMonoid α] (w : Sym2 A.boundary.Vertex → α) :
    ∑ i, ∑ x, w (A.sideMap i x) =
      (∑ z, w (A.boundary.boundarySide z)) + 2 • ∑ j, w (A.boundary.joiningSide j) := by
  let copy : A.boundary.Vertex ⊕ Fin n ⊕ Fin n → A.CellSide :=
    Sum.elim (fun z => A.outerCopy (A.boundary.sideStart.symm z))
      (Sum.elim A.exitCopy A.entryCopy)
  have h : Function.Bijective copy := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
    · intro a
      rcases A.cellSide_cases a with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨.inl (A.boundary.sideStart t), by simp [copy]⟩
      · exact ⟨.inr (.inl j), rfl⟩
      · exact ⟨.inr (.inr j), rfl⟩
    · simp only [Fintype.card_sum, BoundaryLists.Vertex, CellSide, Fintype.card_sigma,
        AuxiliaryCell.Vertex, Fintype.card_fin, A.sum_cell_sizes, two_mul]
  simpa only [Fintype.sum_sigma, Fintype.sum_sum_type, copy, Sum.elim_inl, Sum.elim_inr,
    A.sideMap_outerCopy, Equiv.apply_symm_apply, exitCopy, entryCopy, A.sideMap_exit,
    A.sideMap_entry, two_nsmul] using (h.sum_comp (fun a => w (A.sideMap a.1 a.2))).symm

theorem sum_cell_perimeters :
    ∑ i, (A.cell i).perimeter = A.perimeter + 2 * A.separatorLengthSum := by
  simpa only [AuxiliaryCell.perimeter, perimeter, separatorLengthSum, sideMap,
    BoundaryLists.edgeLength_mk, A.develop_vertexMap, A.edgeLength_joiningSide,
    two_mul, two_nsmul] using A.sum_sideMap (A.boundary.edgeLength A.develop)

theorem perimeter_eq_sub :
    A.perimeter = (∑ i, (A.cell i).perimeter) - 2 * A.separatorLengthSum := by
  rw [A.sum_cell_perimeters, add_sub_cancel_right]

end AuxiliaryDevelopment

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def cellPerimeter (k : Fin (n + 1)) : ℝ :=
  ∑ x, dist (C.vertex k x) (C.vertex k (x + 1))

theorem tendsto_cellPerimeter (k : Fin (n + 1)) :
    Tendsto (fun t => ((D.test t).cell k).perimeter) atTop (𝓝 (C.cellPerimeter k)) := by
  refine (tendsto_finsetSum Finset.univ fun x _ =>
    (C.tendsto_vertex k x).dist (C.tendsto_vertex k (x + 1))).congr fun t => ?_
  simp only [D.cellIndex_add_one]
  exact Equiv.sum_comp (D.cellIndex t k).toEquiv
    (fun x => dist (((D.test t).cell k).vertex x) (((D.test t).cell k).vertex (x + 1)))

theorem sum_dist_contractedVertex (k : Fin (n + 1)) :
    ∑ i, dist (C.contractedVertex k i) (C.contractedVertex k (i + 1)) =
      C.cellPerimeter k := by
  let f := fun x => dist (C.vertex k x) (C.vertex k (x + 1))
  have h : ∑ x ∈ C.positiveGaps k, f x = C.cellPerimeter k := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    exact (C.dist_eq_zero_iff k x).mpr ((C.notMem_positiveGaps k x).mp hx)
  simp only [C.contractedVertex_add_one]
  exact (Equiv.sum_comp (C.contractedNumbering k).toEquiv
    (fun j => f (CyclicContraction.start (C.positiveGaps k) j))).trans
      ((CyclicContraction.sum_start _ f).trans h)

theorem contractedTest_cell_perimeter (a : Fin (D.blockCount + 1)) :
    (C.contractedTest.cell a).perimeter = C.cellPerimeter (D.survivingCell a) := by
  have hv (i : (C.contractedTest.cell a).Vertex) :
      (C.contractedTest.cell a).vertex i = C.contractedVertex (D.survivingCell a) i :=
    C.circleMap_contractedAngles _ i
  simp only [AuxiliaryCell.perimeter, hv]
  exact C.sum_dist_contractedVertex _

theorem contractedTest_sum_cell_perimeters :
    ∑ a, (C.contractedTest.cell a).perimeter = ∑ k, C.cellPerimeter k := by
  simp only [C.contractedTest_cell_perimeter]
  exact Equiv.sum_comp D.survivingCellEquiv.toEquiv C.cellPerimeter

theorem tendsto_sum_cell_perimeters_contractedTest :
    Tendsto (fun t => ∑ k, ((D.test t).cell k).perimeter) atTop
      (𝓝 (∑ a, (C.contractedTest.cell a).perimeter)) := by
  rw [C.contractedTest_sum_cell_perimeters]
  exact tendsto_finsetSum _ fun k _ => C.tendsto_cellPerimeter k

theorem contractedTest_separatorLengthSum :
    C.contractedTest.separatorLengthSum = ∑ j, dist (D.L j) (D.U j) := by
  unfold AuxiliaryDevelopment.separatorLengthSum
  rw [← Equiv.sum_comp D.separatorEquiv.toEquiv]
  simp only [OrderIso.coe_toEquiv, C.contractedTest_separator]
  rfl

theorem tendsto_separatorLengthSum_contractedTest :
    Tendsto (fun t => (D.test t).separatorLengthSum) atTop
      (𝓝 C.contractedTest.separatorLengthSum) := by
  rw [C.contractedTest_separatorLengthSum]
  exact tendsto_finsetSum _ fun j _ => (D.tendsto_L j).dist (D.tendsto_U j)

theorem tendsto_perimeter_contractedTest :
    Tendsto (fun t => (D.test t).perimeter) atTop (𝓝 C.contractedTest.perimeter) := by
  rw [C.contractedTest.perimeter_eq_sub]
  exact (C.tendsto_sum_cell_perimeters_contractedTest.sub
    (C.tendsto_separatorLengthSum_contractedTest.const_mul 2)).congr
      fun t => (D.test t).perimeter_eq_sub.symm

end CellLimits

def AuxiliaryTest.triple (T : AuxiliaryTest n) : ℝ × ℝ × ℝ :=
  (T.distance, T.perimeter, T.separatorSumSq)

def thresholdTriples (M B : ℕ) (r₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun a => a.2.triple) '' thresholdFamily M B r₀

namespace IsAuxiliaryThreshold

variable (hr : IsAuxiliaryThreshold M B r₀)
include hr

theorem thresholdTriples_nonempty : (thresholdTriples M B r₀).Nonempty :=
  hr.nonempty.image _

theorem exists_triple_limit (hw : weakPrices.Nonempty) (hM : 3 ≤ M)
    (F : ℕ → Σ m, AuxiliaryTest m) (hF : ∀ t, F t ∈ thresholdFamily M B r₀) :
    ∃ (m : ℕ) (φ : ℕ ↪o ℕ) (T : AuxiliaryTest m), ⟨m, T⟩ ∈ thresholdFamily M B r₀ ∧
      Tendsto (fun t => (F (φ t)).2.triple) atTop (𝓝 T.triple) := by
  obtain ⟨n, φ, D, C, hφ, hm, hd, _, hQ⟩ := hr.exists_contractedTest_limit hw hM F hF
  have hp : Tendsto (fun t => (F (φ t)).2.perimeter) atTop (𝓝 C.contractedTest.perimeter) :=
    C.tendsto_perimeter_contractedTest.congr fun t => by rw [hφ t]
  exact ⟨D.blockCount, φ, C.contractedTest, hm, hd.prodMk_nhds (hp.prodMk_nhds hQ)⟩

theorem isSeqCompact_thresholdTriples (hw : weakPrices.Nonempty) (hM : 3 ≤ M) :
    IsSeqCompact (thresholdTriples M B r₀) := by
  intro x hx
  change ∀ t, ∃ a ∈ thresholdFamily M B r₀, a.2.triple = x t at hx
  choose F hF heq using hx
  obtain ⟨m, φ, T, hT, ht⟩ := hr.exists_triple_limit hw hM F hF
  exact ⟨T.triple, ⟨⟨m, T⟩, hT, rfl⟩, φ, φ.strictMono, ht.congr fun t => heq (φ t)⟩

theorem isCompact_thresholdTriples (hw : weakPrices.Nonempty) (hM : 3 ≤ M) :
    IsCompact (thresholdTriples M B r₀) :=
  (hr.isSeqCompact_thresholdTriples hw hM).isCompact

end IsAuxiliaryThreshold

end DelaunayDirect.SaturatedPrice
