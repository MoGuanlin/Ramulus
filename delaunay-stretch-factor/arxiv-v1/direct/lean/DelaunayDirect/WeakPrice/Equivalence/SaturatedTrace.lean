module

public import DelaunayDirect.WeakPrice.Equivalence.EqualSignBoundary
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set Filter
open scoped NNReal Topology

namespace TerminalRefinement

def ReadingZSecantBound (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1,
    ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, |slope (f t k) z z'| ≤ P

variable {P t k z z' : ℝ} {f : ℝ → ℝ → ℝ → ℝ}

theorem ReadingZSecantBound.abs_sub_le (hz : ReadingZSecantBound P f)
    (ht : t ∈ Ioo 0 1) (hk : k ∈ Icc (-1) 1) (hu : z ∈ Icc 0 1) (hv : z' ∈ Icc 0 1) :
    |f t k z - f t k z'| ≤ P * |z - z'| := by
  have h := mul_le_mul_of_nonneg_left (hz t ht k hk z' hv z hu) (abs_nonneg (z - z'))
  rw [← abs_mul, ← smul_eq_mul, sub_smul_slope, vsub_eq_sub, mul_comm _ P] at h
  exact h

end TerminalRefinement

end DelaunayDirect
