import DelaunayDirect.EndRegions.ProfileSecondRowData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileSecondRow

theorem meshCheck : ratRow.mesh.Check 1 ratRow.entry.v (ratRow.entry.p 6) := by
  decide +kernel

theorem narrowCheck : ratRow.NarrowCheck := by
  decide +kernel

theorem tubeCheck : ratRow.tubeCoeffs 224 14 ≤ ratRow.vc 14 := by
  decide +kernel

end DelaunayDirect.EndRegions.ProfileSecondRow
