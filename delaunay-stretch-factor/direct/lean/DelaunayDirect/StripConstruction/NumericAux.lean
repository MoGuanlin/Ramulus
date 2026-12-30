import DelaunayDirect.NumericInterface

namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

def ProfileSumBound (r t : ℝ) : Prop := r + t ∈ Ioo (184 / 100) (192 / 100)

structure MatchAngleBounds (M : MatchingRootBounds) : Prop where
  beta₀ : M.beta_fam M.C_circ (r0_of M.a0) ∈ Ioo (10692 / 10000) (10693 / 10000)
  betaX : M.beta_fam M.C_circ M.x_star ∈ Ioo (5957 / 10000) (5959 / 10000)
  betaY : M.beta_fam M.C_circ M.y_star ∈ Ioo (6882 / 10000) (6884 / 10000)
  T : T_b (π - M.x_star - M.y_star) ∈ Ioo (7121 / 10000) (7124 / 10000)
  R : R_b (π - M.x_star - M.y_star) ∈ Ioo (293 / 10000) (295 / 10000)

end DelaunayDirect.StripConstruction
