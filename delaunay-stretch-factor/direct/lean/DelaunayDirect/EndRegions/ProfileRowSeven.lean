import DelaunayDirect.EndRegions.ProfileRowsSixSevenData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row7 := data7.row data6.nextV data6.nextZ

theorem entry7_rounding :
    let E := row7.entry
    let J := ProfileRatInterval.newtonImage (E.p 4) (E.residual 4) (E.curvature 4)
    (E.p 4).fst < J.fst ∧ J.snd < (E.p 4).snd ∧
      (E.p 5).fst = (E.p 4).fst - 1 / 2 ^ 113 ∧
      (E.p 5).snd = (E.p 4).snd + 1 / 2 ^ 113 ∧ E.p 6 = E.p 5 := by
  decide +kernel

theorem entry7 : ∀ k < 14, row7.entryCoeffs 224 k ≤ row7.vc k := by decide +kernel

theorem tube7 : row7.tubeCoeffs 224 14 ≤ row7.vc 14 := by decide +kernel

theorem check7 : row7.Check 7 224 data7.nextV data7.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry7, tube7⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
