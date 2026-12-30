module

public import DelaunayDirect.WeakPrice.IntegratedErrors.AveragedPartials
public import DelaunayDirect.WeakPrice.IntegratedErrors.ResidualIntegrability

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory Filter

def transverseBox : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

theorem measurableSet_transverseBox : MeasurableSet transverseBox :=
  measurableSet_Icc.prod measurableSet_Icc

end DelaunayDirect.WeakPrice.IntegratedErrors
