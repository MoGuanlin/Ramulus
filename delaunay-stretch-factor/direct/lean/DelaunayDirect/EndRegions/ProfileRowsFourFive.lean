import DelaunayDirect.EndRegions.ProfileRowFive
import DelaunayDirect.EndRegions.ProfileRowFour
import DelaunayDirect.EndRegions.ProfileRowsTwoThree

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRowsFourFive

open DirectModel ProfileRows

def block := ProfileRatRow.pair row4 row5 4 data5.nextV data5.nextZ

theorem blockChecks : ProfileRatRow.Checks block 4 6 224 :=
  ProfileRatRow.Check.pair (B := row5) check4 check5

def rows := ProfileRatRow.join ProfileRowsTwoThree.rows block 4

theorem checks : ProfileRatRow.Checks rows 0 6 224 :=
  ProfileRowsTwoThree.checks.join blockChecks rfl rfl

theorem tableCheck : ProfileRatRow.TableCheck rows 6 224 :=
  checks.table (by decide) le_rfl le_rfl

def table (i : ℕ) := (rows i).real

theorem widths (i : ℕ) (hi : i < 6) : (table (i + 1)).v.radius < 1 / 10 ^ 17 :=
  checks.widths i (Nat.zero_le i) hi

variable {a : ℝ}

theorem table_test (ha : IsCosineRoot a) : IsProfileTableTest a 6 table :=
  tableCheck.test ha

theorem exists_six_steps (ha : IsCosineRoot a) :
    ∃ V Y, IsProfileTable a 6 table V Y ∧
      IsProfileTable a 4 ProfileRowsTwoThree.table V Y ∧
      IsProfileTable a 2 ProfileSecondRow.table V Y ∧
      IsProfileEntry (fun c => V c (profileTime a 5)) (fun c => Y c (profileTime a 5))
        data4.nextV.real data4.nextZ.real ∧
      IsProfileEntry (fun c => V c (profileTime a 6)) (fun c => Y c (profileTime a 6))
        data5.nextV.real data5.nextZ.real ∧
      dist (V profileRef (profileTime a 5)) data4.nextV.real.center < 1 / 10 ^ 17 ∧
      dist (V profileRef (profileTime a 6)) data5.nextV.real.center < 1 / 10 ^ 17 := by
  obtain ⟨V, Y, ht, h4, step⟩ := ProfileRatRow.TableCheck.assemble_join
    (B := block) (m := 3) tableCheck ProfileRowsTwoThree.tableCheck ha (by decide)
  have h2 := ProfileSecondRow.tableCheck.restrict_join (B := ProfileRowsTwoThree.block)
    (m := 1) ha h4 (by decide)
  obtain ⟨e5, err5⟩ := step 4 le_rfl (by decide)
  obtain ⟨e6, err6⟩ := step 5 (by decide) (by decide)
  exact ⟨V, Y, ht, h4, h2, e5, e6, err5, err6⟩

end DelaunayDirect.EndRegions.ProfileRowsFourFive
