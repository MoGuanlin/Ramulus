import DelaunayDirect.EndRegions.ProfileRowRanges
import DelaunayDirect.EndRegions.ProfileRowThree
import DelaunayDirect.EndRegions.ProfileRowTwo
import DelaunayDirect.EndRegions.ProfileSecondRow

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRowsTwoThree

open DirectModel ProfileRows

def block := ProfileRatRow.pair row2 row3 2 data3.nextV data3.nextZ

theorem blockChecks : ProfileRatRow.Checks block 2 4 224 :=
  ProfileRatRow.Check.pair (B := row3) check2 check3

def rows := ProfileRatRow.join ProfileSecondRow.rows block 2

theorem checks : ProfileRatRow.Checks rows 0 4 224 :=
  ProfileSecondRow.checks.join blockChecks rfl rfl

theorem tableCheck : ProfileRatRow.TableCheck rows 4 224 :=
  checks.table (by decide) le_rfl le_rfl

def table (i : ℕ) := (rows i).real

theorem widths (i : ℕ) (hi : i < 4) : (table (i + 1)).v.radius < 1 / 10 ^ 17 :=
  checks.widths i (Nat.zero_le i) hi

variable {a : ℝ}

theorem table_test (ha : IsCosineRoot a) : IsProfileTableTest a 4 table :=
  tableCheck.test ha

theorem exists_four_steps (ha : IsCosineRoot a) :
    ∃ V Y, IsProfileTable a 4 table V Y ∧ IsProfileTable a 2 ProfileSecondRow.table V Y ∧
      IsProfileEntry (fun c => V c (profileTime a 3)) (fun c => Y c (profileTime a 3))
        data2.nextV.real data2.nextZ.real ∧
      IsProfileEntry (fun c => V c (profileTime a 4)) (fun c => Y c (profileTime a 4))
        data3.nextV.real data3.nextZ.real := by
  have tests := table_test ha
  obtain ⟨V, Y, ht⟩ := tests.assemble ha (by decide) (by decide)
  refine ⟨V, Y, ht, (ProfileSecondRow.table_test ha).restrict ht (by decide) ?_,
    tests.entry_succ ht (i := 2) (by decide), ht.entry⟩
  intro i hi
  simp only [table, rows, ProfileRatRow.join, ite_eq_left hi, ProfileSecondRow.table]

end DelaunayDirect.EndRegions.ProfileRowsTwoThree
