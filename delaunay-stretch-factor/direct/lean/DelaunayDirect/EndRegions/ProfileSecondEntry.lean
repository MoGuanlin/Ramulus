import DelaunayDirect.EndRegions.ProfileSecondRowData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileSecondRow

theorem ratEntryCheck : ratRow.entry.Check 1 := by
  decide +kernel

theorem entryCheck : ∀ k < 14, ratRow.entryCoeffs 224 k ≤ ratRow.vc k := by
  decide +kernel

end DelaunayDirect.EndRegions.ProfileSecondRow
