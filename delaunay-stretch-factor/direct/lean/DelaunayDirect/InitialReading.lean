module

public import DelaunayDirect.InitialReading.NumericCert
public import DelaunayDirect.InitialReading.Secants
public import DelaunayDirect.InitialReading.Lipschitz
public import DelaunayDirect.InitialReading.UpperResiduals
public import DelaunayDirect.InitialReading.Residuals

@[expose] public section

namespace DelaunayDirect.InitialReading

open WeakPrice.IntegratedErrors

theorem InitialNumericCert.isWeakReading (C : InitialNumericCert) :
    IsWeakReading C.g (639 / 400 : ℝ) :=
  ⟨C.readingLaws, C.locallyLipschitz_g, C.residuals⟩

theorem exists_weakReading_639_400 (C : InitialNumericCert) :
    ∃ g : WeakPrice.IntegratedErrors.Params → ℝ,
      WeakPrice.IntegratedErrors.IsWeakReading g (639 / 400 : ℝ) :=
  ⟨C.g, C.isWeakReading⟩

end DelaunayDirect.InitialReading
