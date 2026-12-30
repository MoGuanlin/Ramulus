import DelaunayDirect.EndRegions.ProfileRowsTenElevenData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row11 := data11.row data10.nextV data10.nextZ

theorem entry11 : ∀ k < 14, row11.entryCoeffs 224 k ≤ row11.vc k := by decide +kernel

theorem tube11 : row11.tubeCoeffs 224 14 ≤ row11.vc 14 := by decide +kernel

theorem check11 : row11.Check 11 224 data11.nextV data11.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry11, tube11⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
