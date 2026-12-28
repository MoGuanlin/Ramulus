module

public import DelaunayDirect.WeakPrice.IntegratedErrors.AngularSlopeSum
public import DelaunayDirect.WeakPrice.IntegratedErrors.CellResiduals
public import DelaunayDirect.WeakPrice.IntegratedErrors.FaceChordRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import DelaunayDirect.EdgeReading.PolarRate
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.SuccPred

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open MeasureTheory Set
open scoped Function

namespace Grid

variable {n : ℕ}

theorem iUnion_cellBox (hn : 0 < n) : (⋃ C : Cell n, cellBox C) = Q :=
  Subset.antisymm (iUnion_subset cellBox_subset_Q)
    (fun _ hP => mem_iUnion.mpr (exists_cellBox hn hP))

private theorem eq_of_mem_open_closed_interval {x : Fin (n + 1) → ℝ} (hx : Monotone x)
    {i j : Fin n} {t : ℝ} (hi : t ∈ Ioo (x i.castSucc) (x i.succ))
    (hj : t ∈ Icc (x j.castSucc) (x j.succ)) : i = j := by
  apply le_antisymm
  · exact le_of_not_gt fun h => hi.1.not_ge (hj.2.trans (hx (Fin.succ_le_castSucc_iff.mpr h)))
  · exact le_of_not_gt fun h => hi.2.not_ge ((hx (Fin.succ_le_castSucc_iff.mpr h)).trans hj.1)

theorem eq_of_mem_interior_cellBox {C D : Cell n} {P : Params}
    (hC : P ∈ interior (cellBox C)) (hD : P ∈ cellBox D) : C = D := by
  rw [interior_cellBox] at hC
  have hu := (strictMono_unitNode n).monotone
  have hk := (strictMono_labelNode n).monotone
  exact Prod.ext (eq_of_mem_open_closed_interval hu hC.1 hD.1)
    (Prod.ext (eq_of_mem_open_closed_interval hk hC.2.1 hD.2.1)
      (eq_of_mem_open_closed_interval hu hC.2.2 hD.2.2))

theorem pairwise_disjoint_interior_cellBox (n : ℕ) :
    Pairwise (Disjoint on fun C : Cell n => interior (cellBox C)) := by
  intro C D hne
  exact disjoint_left.mpr fun _ hC hD => hne (eq_of_mem_interior_cellBox hC (interior_subset hD))

theorem pairwise_aedisjoint_cellBox (n : ℕ) :
    Pairwise (AEDisjoint volume on cellBox (n := n)) := by
  intro C D hne
  exact (pairwise_disjoint_interior_cellBox n hne).aedisjoint.congr
    (cellBox_ae_eq_interior C) (cellBox_ae_eq_interior D)

theorem integral_Q_eq_sum_cellBox (hn : 0 < n) {f : Params → ℝ} (hf : IntegrableOn f Q) :
    (∫ P in Q, f P) = ∑ C : Cell n, ∫ P in cellBox C, f P := by
  rw [← iUnion_cellBox hn] at hf ⊢
  rw [integral_iUnion_ae (fun C => (measurableSet_cellBox C).nullMeasurableSet)
    (pairwise_aedisjoint_cellBox n) hf, tsum_fintype]

theorem sum_cellVolume_mul_add_div (hn : 0 < n) (f T : Cell n → ℝ) (a b d : ℝ) :
    ∑ C, cellVolume n * (f C + (a + b * T C) / d) =
      (∑ C, cellVolume n * f C) + (2 * a + b * ∑ C, cellVolume n * T C) / d := by
  calc
    _ = (∑ C, cellVolume n * f C) +
        (∑ C, (cellVolume n * a + b * (cellVolume n * T C))) / d := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_cellVolume hn, Finset.mul_sum]

end Grid

open Grid

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m}

theorem A_eq_sum_integral_cellBox (hp : p.Feasible) :
    A p.interpolant p.V =
      ∑ C : Cell (m ^ 2), ∫ P in cellBox C, E p.interpolant p.V P + M p.interpolant P :=
  integral_Q_eq_sum_cellBox hp.grid_pos hp.integrableOn_E_add_M

theorem A_le_J_add_cellMaxT (hp : p.Feasible) :
    A p.interpolant p.V ≤ p.J +
      (200 + 2 * ∑ C, cellVolume (m ^ 2) * cellMaxT p.values C) / (m : ℝ) ^ 2 := by
  rw [hp.A_eq_sum_integral_cellBox]
  refine (Finset.sum_le_sum fun C _ => hp.integral_E_add_M_cellBox_le C).trans_eq ?_
  rw [sum_cellVolume_mul_add_div hp.grid_pos (fun C => p.s C + p.monoSlack C)]
  norm_num [Trial.J]

theorem A_le_J_add_grid_error (hp : p.Feasible) :
    A p.interpolant p.V ≤ p.J + (200 + 64 + 16 * p.J) / (m : ℝ) ^ 2 := by
  refine hp.A_le_J_add_cellMaxT.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _)))
  linarith only [hp.sum_cellVolume_mul_cellMaxT_le]

theorem A_le_slack_bound (hp : p.Feasible) :
    A p.interpolant p.V ≤ p.J + 10 ^ 4 * (1 + p.J) / (m : ℝ) ^ 2 := by
  refine hp.A_le_J_add_grid_error.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _)))
  linarith only [hp.J_nonneg]

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
