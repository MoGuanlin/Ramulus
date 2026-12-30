module

public import Mathlib.Basic.Real.Basic

public section

namespace DelaunayChains.LimitFigure

structure StationaryCenterChecks (d dg dq : ℝ) : Prop where
  residual : |d| < 1 / 10 ^ 13
  gradient_sq : dg ^ 2 + dq ^ 2 < 1 / 10 ^ 24

structure StationaryBoxChecks (dgg dgq dqq : ℝ) : Prop where
  second_minor : 0 < (dgg - 3 / 1000) * (dqq - 3 / 1000) - dgq ^ 2

end DelaunayChains.LimitFigure
