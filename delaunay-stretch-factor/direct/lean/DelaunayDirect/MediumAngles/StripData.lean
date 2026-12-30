module

public import DelaunayDirect.MediumAngles.StripRatio

@[expose] public section

namespace DelaunayDirect.MediumAngles

open Real Set

noncomputable section

def stripBand : Set ℝ := Icc (π - 204 / 100) (204 / 100)

def stripContactCover : Set (ℝ × ℝ) :=
  {q | |q.1 - 1.28688870224| ≤ 0.009 ∧ |q.2 - 0.71225316590| ≤ 0.009}

def stripExterior (A s : ℝ) : Prop :=
  A ∈ stripBand ∧ s ∈ Icc 0 stripCap ∧ (A - sin s, s) ∉ stripContactCover

def stripAngleSlope (s d : ℝ) : ℝ := (1 - cos s) / (1 + cos d)

def stripRatioSlope (s d : ℝ) : ℝ :=
  (cos d * stripAngleSlope s d - sincRatio s d * cos s) / sin s

def exteriorJA (s d m g : ℝ) : ℝ := m + sincRatio s d * g

def exteriorJS (s d m v g : ℝ) : ℝ :=
  -cos s * m - stripRatioSlope s d * v + sincRatio s d * g * cos d * stripAngleSlope s d

end

end DelaunayDirect.MediumAngles
