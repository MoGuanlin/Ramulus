module

public import DelaunayDirect.EdgeReading.SupportingEdges
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Topology.Order.Monotone

@[expose] public section

noncomputable section

namespace DelaunayDirect

open AffineMap EuclideanGeometry Filter Set Topology
open scoped EuclideanSpace

variable {S : Finset Point} {p q z : Point} {f : Point →ₗ[ℝ] ℝ}

namespace EdgeReading

theorem side_cycle (A B P : Point) : side A B P = side P A B :=
  side_eq_areaForm A B P

end EdgeReading

end DelaunayDirect
