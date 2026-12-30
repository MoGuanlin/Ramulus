import Mathlib.Analysis.Normed.Operator.Prod

namespace DelaunayDirect.WordTransfer.Match

noncomputable section

abbrev Triple := ℝ × ℝ × ℝ
abbrev Operator := Triple →L[ℝ] Triple
abbrev Row := Triple →L[ℝ] ℝ

def m : Triple :=
  (1593498601846181 / 10 ^ 15, 1286888702249847 / 10 ^ 15, 1171809061943378 / 10 ^ 15)

def ρ : ℝ := 1 / 10 ^ 12

def coordC : Row := .fst ℝ ℝ (ℝ × ℝ)
def coordX : Row := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))
def coordY : Row := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))

def row (a b c : ℝ) : Row := a • coordC + b • coordX + c • coordY

def Y : Operator :=
  (1 / 10 ^ 6 : ℝ) • (row 756396 0 0).prod
    ((row (-425394641) 217638867 (-56605464)).prod (row 110681734 (-56605464) 18993282))

def rowSum (r : Row) : ℝ := |r (1, 0, 0)| + |r (0, 1, 0)| + |r (0, 0, 1)|

def maxRowSum (A : Operator) : ℝ :=
  max (rowSum (coordC.comp A)) (max (rowSum (coordX.comp A)) (rowSum (coordY.comp A)))

def JacobianBound (J : Operator) : Prop :=
  maxRowSum (ContinuousLinearMap.id ℝ Triple - Y.comp J) < 1 / 5

def DisplacementBound (v : Triple) : Prop := ‖Y v‖ < ρ / 10

end

end DelaunayDirect.WordTransfer.Match
