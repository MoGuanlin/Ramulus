import DelaunayDirect.EndRegions.ProfileFirstRow
import DelaunayDirect.EndRegions.ProfileRatTaylor

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileFirstRow

open DirectModel ProfileFirstMesh ProfileFirstPass ProfileRatInterval ProfileRatSeries Set

variable {a : ℝ}

def tubeCoeffs := coefficients 224 data.cosine data.sine narrowState (bracket 3)

theorem tubeGuard : Guard 224 narrowState (refProduct 224 data.sine) (bracket 3) := by
  decide +kernel

theorem tubeCheck : tubeCoeffs 14 ≤ vc 14 := by decide +kernel

theorem tube_call (ha : IsCosineRoot a) :
    Encloses tubeCoeffs (profileTaylorCall (profileCell (profileTime a 0)) row.narrow (pt 3)) 14 := by
  have h := (ProfileFirstMesh.test ha).trig
  exact tubeGuard.call (co := data.cosine) h.cosine h.sine narrow_round Subset.rfl

end DelaunayDirect.EndRegions.ProfileFirstRow
