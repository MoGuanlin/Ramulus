import DelaunayDirect.EndRegions.ProfileRowsEightNineData
import DelaunayDirect.EndRegions.ProfileRowsTenElevenData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row10 := data10.row data9.nextV data9.nextZ

theorem entry10 : ∀ k < 14, row10.entryCoeffs 224 k ≤ row10.vc k := by decide +kernel

theorem tube10 : row10.tubeCoeffs 224 14 ≤ row10.vc 14 := by decide +kernel

theorem check10 : row10.Check 10 224 data10.nextV data10.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry10, tube10⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
