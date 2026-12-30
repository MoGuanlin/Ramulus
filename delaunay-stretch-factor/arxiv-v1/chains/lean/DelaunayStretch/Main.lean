module

public import DelaunayStretch.Shape.MaximizerShape
public import DelaunayStretch.LowerBound.HexTriangulation

@[expose] public noncomputable section

namespace DelaunayStretch

variable {R : ODERootData} (upper : UpperNumericCertificate R)
include upper

theorem delaunay_upper_bound : DelaunayUpperBound R.U_star :=
  UpperClosure.delaunay_upper_bound_of_attainment upper attained_with_shape

theorem exact_delaunay_stretch (lower : LowerNumericCertificate R) :
    C_D = R.U_star ∧ 1.59349860184618 < C_D ∧ C_D < 1.59349860184619 :=
  LowerBound.exact_stretch_of_upper lower (delaunay_upper_bound upper)

end DelaunayStretch
