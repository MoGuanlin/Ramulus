module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.Topology.GDelta.Basic
public import DelaunayDirect.EdgeReading.TriangleCoverage
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace DelaunayDirect.Geometry

open EuclideanGeometry

namespace TerminalNormalization

noncomputable section

abbrev ofComplex : ℂ ≃ₗᵢ[ℝ] Point := Complex.orthonormalBasisOneI.repr

end

end TerminalNormalization

end DelaunayDirect.Geometry
