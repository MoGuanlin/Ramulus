module

public import DelaunayDirect.WeakPrice.Bridge.CappedScoreBound
public import DelaunayDirect.WeakPrice.Bridge.PolygonFeasibility
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.OneTriangleStep

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice

open Set

namespace UnitPolygon

variable {b n j : ℕ} {V D σ t k z y : ℝ}

open Core

namespace NoHigherScore

variable (hs : NoHigherScore b V) (bound : LiftBound b)
include hs bound

theorem coreValueSpec (hb : 32 ≤ b) (hV : V ∈ Icc (3 / 2) (8 / 5)) :
    CoreValueSpec b V (coreValue b V) :=
  coreValue_spec hb hV bound hs.cappedScoreBound

end NoHigherScore

theorem Core.LiftBound.exists_coreValueSpec (bound : LiftBound b) (hb : 32 ≤ b) :
    ∀ V ∈ Icc (3 / 2) (8 / 5), W b ≤ V → ∃ Q, CoreValueSpec b V Q :=
  fun V hV hWV => ⟨coreValue b V, (W_le_iff.mp hWV).2.coreValueSpec bound hb hV⟩

end UnitPolygon

namespace Repair

open UnitPolygon UnitPolygon.Recovery

variable {U V : ℝ} {l : Level}

namespace PriceBounds

variable (h : PriceBounds U) (hatt : ∃ f, WeakReading f V_W)
include h hatt

theorem exists_coreValueSpec (l : Level) :
    ∀ V ∈ Icc (3 / 2) (8 / 5), W l.b ≤ V → ∃ Q, CoreValueSpec l.b V Q :=
  Core.LiftBound.exists_coreValueSpec (h.liftBound hatt l.b) l.large

end PriceBounds

end Repair

end DelaunayDirect.WeakPrice
