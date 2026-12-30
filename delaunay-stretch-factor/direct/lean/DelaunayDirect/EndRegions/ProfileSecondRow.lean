import DelaunayDirect.EndRegions.ProfileFirstTaylor
import DelaunayDirect.EndRegions.ProfileSecondEntry
import DelaunayDirect.EndRegions.ProfileSecondTube

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileSecondRow

open DirectModel

theorem ratCheck : ratRow.Check 1 224 data.nextV data.nextZ := by
  refine ⟨ratEntryCheck, meshCheck, narrowCheck, ?_, ⟨entryCheck, tubeCheck⟩, ?_⟩ <;> decide +kernel

theorem hull_eq : ratRow.withHull 224 = ratRow :=
  ProfileRatRow.CoeffCheck.withHull_eq ⟨entryCheck, tubeCheck⟩

def rows : ℕ → ProfileRatRow :=
  ProfileRatRow.join
    (ProfileFirstRow.ratRow.single 0 ProfileFirstRow.nextV ProfileFirstMesh.nextZ)
    (ratRow.single 1 data.nextV data.nextZ) 1

theorem checks : ProfileRatRow.Checks rows 0 2 224 :=
  ProfileFirstRow.ratCheck.single.join ratCheck.single rfl rfl

theorem tableCheck : ProfileRatRow.TableCheck rows 2 224 :=
  checks.table (by decide) le_rfl le_rfl

def table (i : ℕ) := (rows i).real

variable {a : ℝ}

theorem row_test (ha : IsCosineRoot a) :
    IsProfileRowTest (profileTime a 1) ratRow.real data.nextV.real data.nextZ.real :=
  ratCheck.test ha (by decide)

theorem table_test (ha : IsCosineRoot a) : IsProfileTableTest a 2 table :=
  tableCheck.test ha

theorem widths :
    ProfileFirstRow.nextV.real.radius < 1 / 10 ^ 17 ∧ data.nextV.real.radius < 1 / 10 ^ 17 :=
  ⟨ProfileFirstRow.ratCheck.width, ratCheck.width⟩

theorem exists_two_steps (ha : IsCosineRoot a) :
    ∃ V Y, IsProfileTable a 2 table V Y ∧
      IsProfileEntry (fun c => V c (profileTime a 2)) (fun c => Y c (profileTime a 2))
        data.nextV.real data.nextZ.real ∧
      dist (V profileRef (profileTime a 1)) ProfileFirstRow.nextV.real.center < 1 / 10 ^ 17 ∧
      dist (V profileRef (profileTime a 2)) data.nextV.real.center < 1 / 10 ^ 17 := by
  obtain ⟨V, Y, h⟩ := (table_test ha).assemble ha (by decide) (by decide)
  exact ⟨V, Y, h, h.entry, h.accurate 0 (by decide), h.accurate 1 (by decide)⟩

end DelaunayDirect.EndRegions.ProfileSecondRow
