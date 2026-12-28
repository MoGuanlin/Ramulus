module

public import DelaunayDirect.EdgeReading.TriangleHeight
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.Ordered

@[expose] public section

noncomputable section

namespace DelaunayDirect

open AffineMap Set
open scoped EuclideanSpace

namespace EdgeReading

variable {V A B X Y Z : Point}

theorem triangleHeight_lt_one_iff :
    triangleHeight V A B Y < 1 ↔ 0 < side A B Y * side A B V := by
  rw [triangleHeight_apply, sub_lt_self_iff, div_pos_iff, mul_pos_iff]

end EdgeReading

end DelaunayDirect
