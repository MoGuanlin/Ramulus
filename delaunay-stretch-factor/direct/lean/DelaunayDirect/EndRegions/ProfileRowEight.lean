import DelaunayDirect.EndRegions.ProfileRowsEightNineData
import DelaunayDirect.EndRegions.ProfileRowsSixSevenData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row8 := data8.row data7.nextV data7.nextZ

theorem cell8_rounding :
    let J := ProfileRatInterval.newtonImage (row8.pt 2) (row8.residual 2) (row8.curvature 2)
    J.fst < (row8.pt 2).fst ∧ (row8.pt 2).snd < J.snd ∧
      (row8.pt 3).fst = (row8.pt 2).fst - 1 / 2 ^ 40 ∧
      (row8.pt 3).snd = (row8.pt 2).snd + 1 / 2 ^ 40 := by
  decide +kernel

theorem entry8 : ∀ k < 14, row8.entryCoeffs 224 k ≤ row8.vc k := by decide +kernel

theorem tube8 : row8.tubeCoeffs 224 14 ≤ row8.vc 14 := by decide +kernel

theorem check8 : row8.Check 8 224 data8.nextV data8.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry8, tube8⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
