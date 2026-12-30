module

public import DelaunayDirect.EdgeReading.Reading
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.EdgeReading

open Set

def PolarBound (U u v : ℝ) : Prop := u ^ 2 + (max 0 v) ^ 2 ≤ U ^ 2

end DelaunayDirect.EdgeReading
