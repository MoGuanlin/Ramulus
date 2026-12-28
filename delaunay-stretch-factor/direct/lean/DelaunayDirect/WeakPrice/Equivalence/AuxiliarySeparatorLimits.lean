module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryInterpolantBounds
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Choose
import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set Filter AffineMap
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

def AuxiliaryDevelopment.separatorTriples (D : AuxiliaryDevelopment n) (i : Fin n) :
    ℝ × ℂ × ℂ :=
  ((D.separator i).u, (D.separator i).L, (D.separator i).U)

def AuxiliaryDevelopment.separatorSumSq (D : AuxiliaryDevelopment n) : ℝ :=
  ∑ i, (‖(D.separator i).U‖ ^ 2 + ‖(D.separator i).L‖ ^ 2)

structure SeparatorLimits (M B : ℕ) (r₀ : ℝ) (n : ℕ) where
  threshold : IsAuxiliaryThreshold M B r₀
  prices : weakPrices.Nonempty
  reserve : 3 ≤ M
  test : ℕ → AuxiliaryTest n
  mem : ∀ k, ⟨n, test k⟩ ∈ thresholdFamily M B r₀
  boundary : BoundaryLists n
  fixed : ∀ k, (test k).boundary = boundary
  u : Fin n → ℝ
  L : Fin n → ℂ
  U : Fin n → ℂ
  converges : Tendsto (fun k => (test k).separatorTriples) atTop (𝓝 fun i => (u i, L i, U i))

private theorem test_of_boundary_eq (a : Σ m, AuxiliaryTest m) {C : BoundaryLists n}
    (h : (⟨a.1, a.2.boundary⟩ : Σ m, BoundaryLists m) = ⟨n, C⟩) :
    ∃ T : AuxiliaryTest n, a = ⟨n, T⟩ ∧ T.boundary = C := by
  rcases a with ⟨m, T⟩
  cases h
  exact ⟨T, rfl, rfl⟩

theorem IsAuxiliaryThreshold.exists_separatorLimits (hr : IsAuxiliaryThreshold M B r₀)
    (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (F : ℕ → Σ m, AuxiliaryTest m)
    (hF : ∀ k, F k ∈ thresholdFamily M B r₀) :
    ∃ (n : ℕ) (φ : ℕ ↪o ℕ) (D : SeparatorLimits M B r₀ n),
      ∀ k, F (φ k) = ⟨n, D.test k⟩ := by
  obtain ⟨n, C, φ, _, hφ⟩ := BoundaryLists.exists_fixed_type_subseq
    (M := M) (b := leastBudget M B) (fun k => ⟨(F k).1, (F k).2.boundary⟩) (fun k => (hF k).1)
  choose T hT hC using fun k => test_of_boundary_eq (F (φ k)) (hφ k)
  have hm (k : ℕ) : ⟨n, T k⟩ ∈ thresholdFamily M B r₀ := by
    rw [← hT k]
    exact hF _
  have hc := isCompact_univ_pi fun _ : Fin n =>
    isCompact_separatorBox (separatorClearance M B r₀)
  obtain ⟨p, _, ψ, hψ, hp⟩ := hc.tendsto_subseq (x := fun k => (T k).separatorTriples)
    (fun k i _ => hr.separator_mem_box hw hM (hm k) i)
  exact ⟨n, (OrderEmbedding.ofStrictMono ψ hψ).comp φ, {
    threshold := hr
    prices := hw
    reserve := hM
    test := T ∘ ψ
    mem := fun k => hm (ψ k)
    boundary := C
    fixed := fun k => hC (ψ k)
    u := fun i => (p i).1
    L := fun i => (p i).2.1
    U := fun i => (p i).2.2
    converges := hp }, fun k => hT (ψ k)⟩

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

def subseq (φ : ℕ ↪o ℕ) : SeparatorLimits M B r₀ n where
  test := D.test ∘ φ
  mem k := D.mem (φ k)
  fixed k := D.fixed (φ k)
  converges := D.converges.comp φ.strictMono.tendsto_atTop
  __ := D

include D in
theorem pos : 0 < n := Nat.lt_of_succ_lt_succ (D.threshold.two_le_cells (D.mem 0))

theorem charge_eq : D.boundary.charge M = leastBudget M B := by
  rw [← D.fixed 0]
  exact D.threshold.charge_eq D.prices (D.mem 0)

include D in
theorem clearance_pos : 0 < separatorClearance M B r₀ :=
  D.threshold.separatorClearance_pos D.prices

theorem tendsto_u (i : Fin n) :
    Tendsto (fun k => ((D.test k).separator i).u) atTop (𝓝 (D.u i)) :=
  (D.converges.apply_nhds i).fst_nhds

theorem tendsto_L (i : Fin n) :
    Tendsto (fun k => ((D.test k).separator i).L) atTop (𝓝 (D.L i)) :=
  (D.converges.apply_nhds i).snd_nhds.fst_nhds

theorem tendsto_U (i : Fin n) :
    Tendsto (fun k => ((D.test k).separator i).U) atTop (𝓝 (D.U i)) :=
  (D.converges.apply_nhds i).snd_nhds.snd_nhds

theorem monotone_u : Monotone D.u := fun i j hij =>
  le_of_tendsto_of_tendsto' (D.tendsto_u i) (D.tendsto_u j) fun k =>
    (D.test k).strictMono_separator_u.monotone hij

theorem mem_box (i : Fin n) :
    (D.u i, D.L i, D.U i) ∈ separatorBox (separatorClearance M B r₀) :=
  (isCompact_separatorBox _).isClosed.mem_of_tendsto (D.converges.apply_nhds i)
    (.of_forall fun k => D.threshold.separator_mem_box D.prices D.reserve (D.mem k) i)

theorem interior (i : Fin n) : D.u i ∈ Ioo (0 : ℝ) 1 :=
  separatorBox_mark D.clearance_pos (D.mem_box i)

theorem lower (i : Fin n) : (D.L i).im ≤ 0 :=
  le_of_tendsto' (D.tendsto_L i).im fun k => ((D.test k).separator i).lower.le

theorem upper (i : Fin n) : 0 ≤ (D.U i).im :=
  ge_of_tendsto' (D.tendsto_U i).im fun k => ((D.test k).separator i).upper.le

theorem tendsto_separatorSumSq :
    Tendsto (fun k => (D.test k).separatorSumSq) atTop
      (𝓝 (∑ i, (‖D.U i‖ ^ 2 + ‖D.L i‖ ^ 2))) :=
  tendsto_finsetSum _ fun i _ =>
    ((D.tendsto_U i).norm.pow 2).add ((D.tendsto_L i).norm.pow 2)

theorem tendsto_dist_L (i : Fin n) :
    Tendsto (fun k => dist ((D.test k).separator i).L ((D.test k).separator i).u)
      atTop (𝓝 (dist (D.L i) (D.u i))) :=
  (D.tendsto_L i).dist (D.tendsto_u i).ofReal

theorem tendsto_dist_U (i : Fin n) :
    Tendsto (fun k => dist ((D.test k).separator i).U ((D.test k).separator i).u)
      atTop (𝓝 (dist (D.U i) (D.u i))) :=
  (D.tendsto_U i).dist (D.tendsto_u i).ofReal

theorem dist_mem (i : Fin n) :
    dist (D.L i) (D.u i) ∈
        Icc (separatorClearance M B r₀) (1 / (4 * separatorClearance M B r₀)) ∧
      dist (D.U i) (D.u i) ∈
        Icc (separatorClearance M B r₀) (1 / (4 * separatorClearance M B r₀)) := by
  have h k := D.threshold.separator_dist_mem D.prices D.reserve (D.mem k) i
  exact ⟨isClosed_Icc.mem_of_tendsto (D.tendsto_dist_L i) (.of_forall fun k => (h k).1),
    isClosed_Icc.mem_of_tendsto (D.tendsto_dist_U i) (.of_forall fun k => (h k).2)⟩

theorem product_mem (i : Fin n) :
    dist (D.U i) (D.u i) * dist (D.L i) (D.u i) ∈
      Icc (separatorClearance M B r₀ ^ 2) (D.u i * (1 - D.u i)) := by
  have h k := D.threshold.separator_product_mem D.prices D.reserve (D.mem k) i
  have hp := (D.tendsto_dist_U i).mul (D.tendsto_dist_L i)
  have hu := D.tendsto_u i
  exact ⟨ge_of_tendsto' hp fun k => (h k).1,
    le_of_tendsto_of_tendsto' hp (hu.mul (hu.const_sub 1)) fun k => (h k).2⟩

theorem sbtw (i : Fin n) : Sbtw ℝ (D.L i) (D.u i : ℂ) (D.U i) := by
  obtain ⟨hl, hu⟩ := D.dist_mem i
  refine ⟨dist_add_dist_eq_iff.mp ?_, (dist_pos.mp (D.clearance_pos.trans_le hl.1)).symm,
    (dist_pos.mp (D.clearance_pos.trans_le hu.1)).symm⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((D.tendsto_dist_L i).add ((D.tendsto_u i).ofReal.dist (D.tendsto_U i)))
    ((D.tendsto_L i).dist (D.tendsto_U i)) (.of_forall fun k =>
      dist_add_dist_of_mem_segment
        (openSegment_subset_segment ℝ _ _ ((D.test k).separator i).onSide))

theorem ne (i : Fin n) : D.L i ≠ D.U i := (D.sbtw i).left_ne_right

theorem onSide (i : Fin n) : (D.u i : ℂ) ∈ openSegment ℝ (D.L i) (D.U i) := by
  rw [openSegment_eq_image_lineMap]
  exact (D.sbtw i).mem_image_Ioo

end SeparatorLimits

end DelaunayDirect.SaturatedPrice
