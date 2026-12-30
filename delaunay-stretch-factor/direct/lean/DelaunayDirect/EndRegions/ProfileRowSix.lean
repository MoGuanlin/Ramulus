import DelaunayDirect.EndRegions.ProfileRowsFourFiveData
import DelaunayDirect.EndRegions.ProfileRowsSixSevenData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row6 := data6.row data5.nextV data5.nextZ

theorem entry6 : ∀ k < 14, row6.entryCoeffs 224 k ≤ row6.vc k := by decide +kernel

theorem tube6 : row6.tubeCoeffs 224 14 ≤ row6.vc 14 := by decide +kernel

theorem check6 : row6.Check 6 224 data6.nextV data6.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry6, tube6⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
