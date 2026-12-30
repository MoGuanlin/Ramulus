module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DelaunayDirect.SignChanges

noncomputable section

def cornerEps : ℝ := 1 / 10000

def CornerJ (jp : ℝ) : Prop := jp < 2

structure CornerAngles (cotA cotσ sφ : ℝ) : Prop where
  sum_lt : cotA + cotσ < -3 / 10
  sin_gt : 7 / 10 < sφ
  abs_lt : |cotA| < 1

structure CornerSlopes (C sφ Z DA Dy EA Ey : ℝ) : Prop where
  dy_gt : 18 / 10 < Dy
  da_lt : DA < 1
  margin : 0 < -EA + Ey / Dy * DA +
    min (C * (Z + Ey / Dy * sφ)) 0 * 72 * cornerEps

def CornerHTest (dyLo daHi : ℤ) : Prop :=
  31665934879949 < dyLo ∧ daHi < 17592186044416

def CornerMarginTest (lo : ℤ) : Prop := 0 < lo

namespace ProfileGrid

def CurvatureTest (lo hi : ℝ) : Prop := 0 < lo ∧ hi < 1

def ClockTest (rateHi speedLo : ℝ) : Prop :=
  rateHi < 0 ∧ 3518437208884 / 2 ^ 44 < speedLo

def WidthTest (width : ℤ) : Prop := width < 2 ^ 44 / 1000000

def CrossingTest (tLo tHi leftLo rightHi : ℝ) : Prop :=
  tHi < leftLo ∧ rightHi < tLo

def StartAngleTest (lo hi : ℝ) : Prop :=
  18809565318690 / 2 ^ 44 < lo ∧ hi < 18811324537294 / 2 ^ 44

def StartSignTest (kHi pLo : ℝ) : Prop := kHi < 0 ∧ 0 < pLo

def TrigMidpointTest (m : ℤ) : Prop := -(8 * 2 ^ 44) ≤ m ∧ m ≤ 8 * 2 ^ 44

def SlopeTest (tHi fLo qLo qHi slopeLo slopeHi : ℝ) : Prop :=
  (tHi < qLo ∧ 0 < slopeLo) ∨ (qHi < fLo ∧ slopeHi < 0)

def ParameterMidpointTest (tHi fLo m : ℝ) : Prop := tHi ≤ m ∧ m ≤ fLo

def GapTest (hi : ℝ) : Prop := hi ≤ 0

end ProfileGrid

end

end DelaunayDirect.SignChanges
