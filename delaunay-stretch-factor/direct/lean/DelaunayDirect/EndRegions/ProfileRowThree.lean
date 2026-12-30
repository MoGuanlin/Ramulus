import DelaunayDirect.EndRegions.ProfileRowsTwoThreeData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row3 := data3.row data2.nextV data2.nextZ

theorem entry3 : ∀ k < 14, row3.entryCoeffs 224 k ≤ row3.vc k := by decide +kernel

theorem tube3 : row3.tubeCoeffs 224 14 ≤ row3.vc 14 := by decide +kernel

theorem check3 : row3.Check 3 224 data3.nextV data3.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry3, tube3⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
