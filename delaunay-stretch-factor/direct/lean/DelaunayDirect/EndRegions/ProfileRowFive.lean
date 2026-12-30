import DelaunayDirect.EndRegions.ProfileRowsFourFiveData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row5 := data5.row data4.nextV data4.nextZ

theorem entry5 : ∀ k < 14, row5.entryCoeffs 224 k ≤ row5.vc k := by decide +kernel

theorem tube5 : row5.tubeCoeffs 224 14 ≤ row5.vc 14 := by decide +kernel

theorem check5 : row5.Check 5 224 data5.nextV data5.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry5, tube5⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
