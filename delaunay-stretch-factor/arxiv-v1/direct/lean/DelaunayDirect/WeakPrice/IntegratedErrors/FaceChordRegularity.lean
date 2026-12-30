module

public import DelaunayDirect.EdgeReading.Normalize
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.Topology.GDelta.Basic
public import DelaunayDirect.EdgeReading.TriangleCoverage
public import DelaunayDirect.WeakPrice.IntegratedErrors.TransverseBound
public import Mathlib.Analysis.Normed.Module.Normalize
public import DelaunayDirect.EdgeReading.PolarSegment
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open AffineMap Real Set
open scoped NNReal

variable {g : Params → ℝ} {P : Params} {V s : ℝ}

theorem interior_Q : interior Q = Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1 := by
  simp only [Q, interior_prod_eq, interior_Icc]

end DelaunayDirect.WeakPrice.IntegratedErrors
