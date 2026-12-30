import DelaunayDirect.EndRegions.ProfileRowsTwoThreeData
import DelaunayDirect.EndRegions.ProfileSecondRowData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row2 := data2.row ProfileSecondRow.data.nextV ProfileSecondRow.data.nextZ

theorem entry2 : ∀ k < 14, row2.entryCoeffs 224 k ≤ row2.vc k := by decide +kernel

theorem tube2 : row2.tubeCoeffs 224 14 ≤ row2.vc 14 := by decide +kernel

theorem check2 : row2.Check 2 224 data2.nextV data2.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry2, tube2⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
