import DelaunayDirect.EndRegions.ProfileRowsFourFiveData
import DelaunayDirect.EndRegions.ProfileRowsTwoThreeData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row4 := data4.row data3.nextV data3.nextZ

theorem entry4_rounding :
    let E := row4.entry
    let J := ProfileRatInterval.newtonImage (E.p 4) (E.residual 4) (E.curvature 4)
    (E.p 4).fst < J.fst ∧ J.snd < (E.p 4).snd ∧
      (E.p 5).fst = (E.p 4).fst - 1 / 2 ^ 114 ∧
      (E.p 5).snd = (E.p 4).snd - 1 / 2 ^ 114 ∧ E.p 6 = E.p 5 := by
  decide +kernel

theorem entry4 : ∀ k < 14, row4.entryCoeffs 224 k ≤ row4.vc k := by decide +kernel

theorem tube4 : row4.tubeCoeffs 224 14 ≤ row4.vc 14 := by decide +kernel

theorem check4 : row4.Check 4 224 data4.nextV data4.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry4, tube4⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
