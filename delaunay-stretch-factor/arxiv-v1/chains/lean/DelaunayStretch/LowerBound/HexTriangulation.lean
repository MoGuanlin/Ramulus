module

public import DelaunayStretch.Transfer
public import DelaunayStretch.LowerBound.FiniteWitnesses

@[expose] public noncomputable section

namespace DelaunayStretch
open LowerBound.TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R)
include C

theorem delaunay_lower_bound : DelaunayWitnesses R.U_star := by
  intro ε hε
  exact ⟨witnessSites C hε, witnessTriangulation C hε, witnessSource C hε, witnessSink C hε,
    witnessSource_ne_sink C hε, (witness_stretch_mem C hε).1⟩

namespace LowerBound
open Filter
open scoped Topology

theorem exact_stretch_of_upper (upper : DelaunayUpperBound R.U_star) :
    C_D = R.U_star ∧ 1.59349860184618 < C_D ∧ C_D < 1.59349860184619 := by
  rw [C_D_eq_of_bounds upper (delaunay_lower_bound C)]
  exact ⟨rfl, R.U_bracket⟩

end LowerBound
end DelaunayStretch
