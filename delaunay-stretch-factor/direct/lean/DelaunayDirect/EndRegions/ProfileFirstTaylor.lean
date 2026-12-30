import DelaunayDirect.EndRegions.ProfileFirstTaylorEntry
import DelaunayDirect.EndRegions.ProfileFirstTaylorTube
import DelaunayDirect.EndRegions.ProfileRatRowTest

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileFirstRow

open DirectModel ProfileFirstMesh ProfileFirstPass Real

variable {a : ℝ}

def ratEntry : ProfileRatEntry where
  v := ProfileRoot.v
  cosine := ProfileRoot.z
  sine := ProfileFirstEntry.sine
  a := ProfileFirstEntry.A
  b := ProfileFirstEntry.B
  left := ProfileFirstEntry.left
  right := ProfileFirstEntry.right
  splitValue := ProfileFirstEntry.splitValue
  halvings := 10
  p := ProfileFirstEntry.bracket
  residual := ProfileFirstEntry.residual
  curvature := ProfileFirstEntry.curvature

def ratRow : ProfileRatRow where
  entry := ratEntry
  mesh := data
  narrowState := narrowState
  pt := bracket
  residual := residual
  curvature := curvature
  vc := vc
  statePoly := statePoly
  slopePoly := slopePoly
  vm := vm
  vp := vp
  vpp := vpp

theorem ratEntryCheck : ratRow.entry.Check 0 := by
  simp only [ratRow]
  refine ⟨ProfileFirstEntry.trigCheck, ?_, ?_, ?_, ?_, ProfileFirstEntry.bisection, ?_, ?_⟩ <;>
    decide +kernel

theorem coeffCheck : ratRow.CoeffCheck 224 := by
  have he : ratRow.entryCoeffs 224 = entryCoeffs := rfl
  have ht : ratRow.tubeCoeffs 224 = tubeCoeffs := rfl
  rw [ProfileRatRow.CoeffCheck, he, ht]
  exact ⟨entryCheck, tubeCheck⟩

theorem hull_eq : ratRow.withHull 224 = ratRow := coeffCheck.withHull_eq

theorem meshCheck : ratRow.mesh.Check 0 ratRow.entry.v (ratRow.entry.p 6) := by
  simp only [ratRow, ratEntry]
  exact ProfileFirstMesh.check

theorem narrowCheck : ratRow.NarrowCheck := by
  simp only [ProfileRatRow.NarrowCheck, ratRow]
  refine ⟨rfl, ?_, firstCheck, ?_⟩ <;> decide +kernel

theorem guardCheck : ratRow.GuardCheck 224 := by
  simp only [ProfileRatRow.GuardCheck, ratRow, ratEntry]
  exact ⟨entryGuard, tubeGuard⟩

theorem outputCheck : ratRow.OutputCheck nextV nextZ := by
  simp only [ProfileRatRow.OutputCheck, ratRow]
  refine ⟨stateCheck, slopeCheck, lastCheck, ?_, boundsCheck, ?_, ?_, ?_⟩ <;> decide +kernel

theorem ratCheck : ratRow.Check 0 224 nextV nextZ :=
  ⟨ratEntryCheck, meshCheck, narrowCheck, guardCheck, coeffCheck, outputCheck⟩

theorem row_test (ha : IsCosineRoot a) :
    IsProfileRowTest (profileTime a 0) row nextV.real nextZ.real :=
  ratCheck.test ha (by decide)

theorem round (ha : IsCosineRoot a) : Round (profileTime a 0) := (row_test ha).round

theorem exists_first_step (ha : IsCosineRoot a) :
    let t := r0_of a
    let s := profileTime a 1
    ∃ V Y : ℝ → ℝ → ℝ, (∀ c ∈ boxI, V c t = c * cos t - 1) ∧
      (∀ c ∈ boxI, Y c t = cos t) ∧
      IsProfileRow V Y t row.coeff data.real.z data.real.zz data.real.zp vpp.real (pt 6) ∧
      IsProfileEntry (fun c => V c s) (fun c => Y c s) nextV.real nextZ.real ∧
      dist (V profileRef s) nextV.real.center < 1 / 10 ^ 17 :=
  exists_step ha (round ha)

end DelaunayDirect.EndRegions.ProfileFirstRow
