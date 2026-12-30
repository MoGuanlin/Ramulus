import DelaunayDirect.EndRegions.ProfileRowsEightNineData

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRows

def row9 := data9.row data8.nextV data8.nextZ

theorem entry9_rounding :
    let E := row9.entry
    let J := ProfileRatInterval.newtonImage (E.p 4) (E.residual 4) (E.curvature 4)
    (E.p 4).fst < J.fst ∧ J.snd < (E.p 4).snd ∧
      (E.p 5).fst = (E.p 4).fst + 3 / 2 ^ 113 ∧
      (E.p 5).snd = (E.p 4).snd + 1 / 2 ^ 113 ∧ E.p 6 = E.p 5 := by
  decide +kernel

theorem entry9 : ∀ k < 14, row9.entryCoeffs 224 k ≤ row9.vc k := by decide +kernel

theorem tube9 : row9.tubeCoeffs 224 14 ≤ row9.vc 14 := by decide +kernel

theorem check9 : row9.Check 9 224 data9.nextV data9.nextZ := by
  refine ⟨?_, ?_, ?_, ?_, ⟨entry9, tube9⟩, ?_⟩ <;> decide +kernel

end DelaunayDirect.EndRegions.ProfileRows
