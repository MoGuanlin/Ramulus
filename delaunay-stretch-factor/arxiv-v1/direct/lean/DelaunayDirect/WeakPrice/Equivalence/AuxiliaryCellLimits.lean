module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryCenterBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set Filter Metric Real TerminalRefinement
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace BoundaryLists

variable (C : BoundaryLists n) (i : Fin (n + 1))

def cellSize : ℕ :=
  C.lowerSteps i + C.upperSteps i +
    ((if i = 0 then 0 else 1) + (if i = Fin.last n then 0 else 1))

abbrev CellVertex := Fin (C.cellSize i)

instance instNeZeroCellSize : NeZero (C.cellSize i) := by
  have := C.advance i
  unfold cellSize
  exact NeZero.of_pos (by omega)

end BoundaryLists

private theorem count_of_none_iff {a : Option Separator} {p : Prop} [Decidable p]
    (h : a = none ↔ p) : a.isSome.toNat = if p then 0 else 1 := by
  cases a <;> simp_all

theorem AuxiliaryDevelopment.cellSize_eq (A : AuxiliaryDevelopment n) (i : Fin (n + 1)) :
    A.boundary.cellSize i = (A.cell i).n + 1 := by
  rw [← (A.cell i).steps_total, AuxiliaryCell.separatorCount,
    count_of_none_iff (A.entry_none_iff i), count_of_none_iff (A.exit_none_iff i)]
  rfl

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

theorem cellSize_eq (k : ℕ) (i : Fin (n + 1)) :
    D.boundary.cellSize i = ((D.test k).cell i).n + 1 := by
  rw [← D.fixed k, (D.test k).cellSize_eq]

def cellIndex (k : ℕ) (i : Fin (n + 1)) :
    D.boundary.CellVertex i ≃o ((D.test k).cell i).Vertex :=
  Fin.castOrderIso (D.cellSize_eq k i)

@[simp] theorem cellIndex_add_one (k : ℕ) (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    D.cellIndex k i (x + 1) = D.cellIndex k i x + 1 := by
  simp only [Fin.ext_iff, Fin.coe_orderIso_apply, Fin.val_add, Fin.val_one', D.cellSize_eq k i]

def boundaryIndex (k : ℕ) : D.boundary.Vertex ≃o (D.test k).boundary.Vertex :=
  Fin.castOrderIso (congrArg (fun C : BoundaryLists n => C.L + C.U) (D.fixed k).symm)

end SeparatorLimits

structure CellLimits (D : SeparatorLimits M B r₀ n) where
  entry : ∀ i, D.boundary.CellVertex i
  exit : ∀ i, D.boundary.CellVertex i
  vertexMap : ∀ i, D.boundary.CellVertex i → D.boundary.Vertex
  index_entry : ∀ k i, D.cellIndex k i (entry i) = ((D.test k).cell i).entry
  index_exit : ∀ k i, D.cellIndex k i (exit i) = ((D.test k).cell i).exit
  index_vertexMap : ∀ k i x, D.boundaryIndex k (vertexMap i x) =
    (D.test k).vertexMap i (D.cellIndex k i x)
  develop : D.boundary.Vertex → ℂ
  center : Fin (n + 1) → ℂ
  radius : Fin (n + 1) → ℝ
  gap : ∀ i, D.boundary.CellVertex i → ℝ
  tendsto_develop : Tendsto (fun k v => (D.test k).develop (D.boundaryIndex k v))
    atTop (𝓝 develop)
  tendsto_center : ∀ i, Tendsto (fun k => ((D.test k).cell i).center) atTop (𝓝 (center i))
  tendsto_radius : ∀ i, Tendsto (fun k => ((D.test k).cell i).radius) atTop (𝓝 (radius i))
  tendsto_gap : ∀ i x, Tendsto
    (fun k => TerminalRefinement.gap ((D.test k).cell i).θ (D.cellIndex k i x))
    atTop (𝓝 (gap i x))

theorem SeparatorLimits.exists_cellLimits (D : SeparatorLimits M B r₀ n) :
    ∃ φ : ℕ ↪o ℕ, Nonempty (CellLimits (D.subseq φ)) := by
  classical
  let f (k : ℕ) (i : Fin (n + 1)) :=
    ((D.cellIndex k i).symm ((D.test k).cell i).entry,
     (D.cellIndex k i).symm ((D.test k).cell i).exit,
     fun x => (D.boundaryIndex k).symm ((D.test k).vertexMap i (D.cellIndex k i x)))
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  let σ := Nat.orderEmbeddingOfSet (f ⁻¹' {a})
  have hσ (k : ℕ) : f (σ k) = a := (Nat.Subtype.ofNat (f ⁻¹' {a}) k).property
  obtain ⟨R, _, hR⟩ := D.exists_circle_bounds
  have hV := isCompact_univ_pi fun _ : D.boundary.Vertex => isCompact_closedBall (0 : ℂ) R
  have hC := isCompact_univ_pi fun i : Fin (n + 1) =>
    (isCompact_closedBall (0 : ℂ) R).prod
      ((isCompact_Icc (a := separatorClearance M B r₀) (b := R)).prod
        (isCompact_univ_pi fun _ : D.boundary.CellVertex i =>
          isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)))
  let coords (k : ℕ) :=
    (fun v => (D.test k).develop (D.boundaryIndex k v),
     fun i => (((D.test k).cell i).center, ((D.test k).cell i).radius,
       fun x => gap ((D.test k).cell i).θ (D.cellIndex k i x)))
  obtain ⟨⟨p, c⟩, _, τ, hτ, ht⟩ := (hV.prod hC).tendsto_subseq (x := coords ∘ σ) (by
    intro j
    let k := σ j
    refine ⟨fun v _ => mem_closedBall.mpr ?_, fun i _ => ?_⟩
    · exact (dist_zero_right _).trans_le ((hR k).2 _)
    · obtain ⟨ho, hr, _⟩ := (hR k).1 i
      exact ⟨mem_closedBall.mpr ((dist_zero_right _).trans_le ho), hr, fun x _ =>
        Ioo_subset_Icc_self (((D.test k).cell i).ordered.gap_mem (D.cellIndex k i x))⟩)
  let φ := (OrderEmbedding.ofStrictMono τ hτ).comp σ
  have hf (k : ℕ) (i : Fin (n + 1)) : f (φ k) i = a i := congrFun (hσ (τ k)) i
  refine ⟨φ, ⟨{
    entry := fun i => (a i).1
    exit := fun i => (a i).2.1
    vertexMap := fun i => (a i).2.2
    index_entry := fun k i => ?_
    index_exit := fun k i => ?_
    index_vertexMap := fun k i x => ?_
    develop := p
    center := fun i => (c i).1
    radius := fun i => (c i).2.1
    gap := fun i => (c i).2.2
    tendsto_develop := ht.fst_nhds
    tendsto_center := fun i => (ht.snd_nhds.apply_nhds i).fst_nhds
    tendsto_radius := fun i => (ht.snd_nhds.apply_nhds i).snd_nhds.fst_nhds
    tendsto_gap := fun i x => (ht.snd_nhds.apply_nhds i).snd_nhds.snd_nhds.apply_nhds x
  }⟩⟩
  · exact ((D.cellIndex (φ k) i).symm_apply_eq.mp (congrArg Prod.fst (hf k i))).symm
  · exact ((D.cellIndex (φ k) i).symm_apply_eq.mp (congrArg (·.2.1) (hf k i))).symm
  · exact ((D.boundaryIndex (φ k)).symm_apply_eq.mp (congrArg (·.2.2 x) (hf k i))).symm

theorem IsAuxiliaryThreshold.exists_cellLimits (hr : IsAuxiliaryThreshold M B r₀)
    (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (F : ℕ → Σ m, AuxiliaryTest m)
    (hF : ∀ k, F k ∈ thresholdFamily M B r₀) :
    ∃ (n : ℕ) (φ : ℕ ↪o ℕ) (D : SeparatorLimits M B r₀ n),
      Nonempty (CellLimits D) ∧ ∀ k, F (φ k) = ⟨n, D.test k⟩ := by
  obtain ⟨n, φ, D, hφ⟩ := hr.exists_separatorLimits hw hM F hF
  obtain ⟨ψ, hψ⟩ := D.exists_cellLimits
  exact ⟨n, ψ.comp φ, D.subseq ψ, hψ, fun k => hφ (ψ k)⟩

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

theorem entry_ne_exit (i : Fin (n + 1)) : C.entry i ≠ C.exit i := by
  intro h
  apply ((D.test 0).cell i).entry_ne_exit
  rw [← C.index_entry, ← C.index_exit, h]

theorem exists_vertexMap (v : D.boundary.Vertex) : ∃ i x, C.vertexMap i x = v := by
  obtain ⟨i, x, hx⟩ := (D.test 0).exists_vertexMap (D.boundaryIndex 0 v)
  refine ⟨i, (D.cellIndex 0 i).symm x, (D.boundaryIndex 0).injective ?_⟩
  rw [C.index_vertexMap, OrderIso.apply_symm_apply, hx]

def vertex (i : Fin (n + 1)) (x : D.boundary.CellVertex i) : ℂ := C.develop (C.vertexMap i x)

theorem tendsto_vertex (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    Tendsto (fun k => ((D.test k).cell i).vertex (D.cellIndex k i x)) atTop
      (𝓝 (C.vertex i x)) := by
  refine (C.tendsto_develop.apply_nhds (C.vertexMap i x)).congr fun k => ?_
  rw [C.index_vertexMap, (D.test k).develop_vertexMap]

theorem source_eq : C.vertex 0 (C.entry 0) = 0 := by
  refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) tendsto_const_nhds fun k => ?_
  rw [C.index_entry, ← (D.test k).develop_vertexMap, (D.test k).vertexMap_source,
    (D.test k).develop_source]

theorem target_eq : C.vertex (Fin.last n) (C.exit (Fin.last n)) = 1 := by
  refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) tendsto_const_nhds fun k => ?_
  rw [C.index_exit, ← (D.test k).develop_vertexMap, (D.test k).vertexMap_target,
    (D.test k).develop_target]

theorem exit_endpoints (j : Fin n) :
    C.vertex j.castSucc (C.exit j.castSucc) = D.L j ∧
      C.vertex j.castSucc (C.exit j.castSucc + 1) = D.U j := by
  constructor
  · refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) (D.tendsto_L j) fun k => ?_
    rw [C.index_exit]
    exact ((D.test k).exit_endpoints j).1
  · refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) (D.tendsto_U j) fun k => ?_
    rw [D.cellIndex_add_one, C.index_exit]
    exact ((D.test k).exit_endpoints j).2

theorem entry_endpoints (j : Fin n) :
    C.vertex j.succ (C.entry j.succ) = D.U j ∧
      C.vertex j.succ (C.entry j.succ + 1) = D.L j := by
  constructor
  · refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) (D.tendsto_U j) fun k => ?_
    rw [C.index_entry]
    exact ((D.test k).entry_endpoints j).1
  · refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) (D.tendsto_L j) fun k => ?_
    rw [D.cellIndex_add_one, C.index_entry]
    exact ((D.test k).entry_endpoints j).2

theorem radius_ge (i : Fin (n + 1)) : separatorClearance M B r₀ ≤ C.radius i :=
  ge_of_tendsto' (C.tendsto_radius i) fun k =>
    (D.threshold.radius_mem D.prices D.reserve (D.mem k) i).1

theorem radius_pos (i : Fin (n + 1)) : 0 < C.radius i :=
  D.clearance_pos.trans_le (C.radius_ge i)

theorem dist_vertex_center (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    dist (C.vertex i x) (C.center i) = C.radius i :=
  tendsto_nhds_unique_of_forall ((C.tendsto_vertex i x).dist (C.tendsto_center i))
    (C.tendsto_radius i) fun k => ((D.test k).cell i).dist_vertex_center _

theorem gap_mem (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    C.gap i x ∈ Icc 0 (2 * π) :=
  isClosed_Icc.mem_of_tendsto (C.tendsto_gap i x) (.of_forall fun k =>
    Ioo_subset_Icc_self (((D.test k).cell i).ordered.gap_mem _))

theorem sum_gap (i : Fin (n + 1)) : ∑ x, C.gap i x = 2 * π := by
  refine tendsto_nhds_unique_of_forall (tendsto_finsetSum _ fun x _ => C.tendsto_gap i x)
    tendsto_const_nhds fun k => ?_
  exact (Equiv.sum_comp (D.cellIndex k i).toEquiv
    (TerminalRefinement.gap ((D.test k).cell i).θ)).trans
    (TerminalRefinement.sum_gap _)

theorem rotate_gap (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    circleMap 0 1 (C.gap i x) * (C.vertex i x - C.center i) =
      C.vertex i (x + 1) - C.center i := by
  have hg : Tendsto (fun k => circleMap 0 1
      (TerminalRefinement.gap ((D.test k).cell i).θ (D.cellIndex k i x)))
      atTop (𝓝 (circleMap 0 1 (C.gap i x))) := by
    simpa only [circleMap_zero, Complex.ofReal_one, one_mul] using
      ((C.tendsto_gap i x).ofReal.mul_const Complex.I).cexp
  have hv (y) := (C.tendsto_vertex i y).sub (C.tendsto_center i)
  refine tendsto_nhds_unique_of_forall (hg.mul (hv x)) (hv (x + 1)) fun k => ?_
  rw [D.cellIndex_add_one]
  exact ((D.test k).cell i).rotate_gap _

end CellLimits

end DelaunayDirect.SaturatedPrice
