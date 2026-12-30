import DelaunayDirect.EndRegions.ProfileFirstRow
import DelaunayDirect.EndRegions.ProfileRatTaylor

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileFirstRow

open DirectModel ProfileRatInterval ProfileRatSeries Set

variable {a : ℝ}

def entryCoeffs := coefficients 224 ProfileRoot.z ProfileFirstEntry.sine
  ProfileRoot.v (ProfileFirstEntry.bracket 6)

theorem entryGuard :
    Guard 224 ProfileRoot.v (refProduct 224 ProfileFirstEntry.sine) (ProfileFirstEntry.bracket 6) := by
  decide +kernel

theorem entryCheck : ∀ i < 14, entryCoeffs i ≤ vc i := by decide +kernel

theorem entry_call (ha : IsCosineRoot a) :
    Encloses entryCoeffs (profileTaylorCall {profileTime a 0} row.v (row.p 6)) 14 := by
  obtain ⟨hc, hs⟩ := ProfileRowTime.entry_trig ha (by decide) ProfileFirstEntry.trigCheck
  exact entryGuard.call (co := ProfileRoot.z)
    (by rw [image_singleton]; exact singleton_subset_iff.mpr hc)
    (by rw [image_singleton]; exact singleton_subset_iff.mpr hs) Subset.rfl Subset.rfl

end DelaunayDirect.EndRegions.ProfileFirstRow
