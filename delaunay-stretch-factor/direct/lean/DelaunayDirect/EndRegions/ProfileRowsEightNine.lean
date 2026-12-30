import DelaunayDirect.EndRegions.ProfileRowEight
import DelaunayDirect.EndRegions.ProfileRowNine
import DelaunayDirect.EndRegions.ProfileRowsSixSeven

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRowsEightNine

open DirectModel ProfileRows

def block := ProfileRatRow.pair row8 row9 8 data9.nextV data9.nextZ

theorem blockChecks : ProfileRatRow.Checks block 8 10 224 :=
  ProfileRatRow.Check.pair (B := row9) check8 check9

def rows := ProfileRatRow.join ProfileRowsSixSeven.rows block 8

theorem checks : ProfileRatRow.Checks rows 0 10 224 :=
  ProfileRowsSixSeven.checks.join blockChecks rfl rfl

theorem tableCheck : ProfileRatRow.TableCheck rows 10 224 :=
  checks.table (by decide) le_rfl le_rfl

def table (i : ℕ) := (rows i).real

theorem widths (i : ℕ) (hi : i < 10) : (table (i + 1)).v.radius < 1 / 10 ^ 17 :=
  checks.widths i (Nat.zero_le i) hi

variable {a : ℝ}

theorem table_test (ha : IsCosineRoot a) : IsProfileTableTest a 10 table :=
  tableCheck.test ha

abbrev EarlierTables (a : ℝ) (V Y : ℝ → ℝ → ℝ) : Prop :=
  IsProfileTable a 8 ProfileRowsSixSeven.table V Y ∧
  IsProfileTable a 6 ProfileRowsFourFive.table V Y ∧
  IsProfileTable a 4 ProfileRowsTwoThree.table V Y ∧
  IsProfileTable a 2 ProfileSecondRow.table V Y

theorem earlier_tables (ha : IsCosineRoot a) {V Y : ℝ → ℝ → ℝ}
    (h8 : IsProfileTable a 8 ProfileRowsSixSeven.table V Y) : EarlierTables a V Y := by
  have h4 := ProfileRowsTwoThree.tableCheck.restrict_join (B := ProfileRowsSixSeven.fourToEight)
    (m := 3) ha h8 (by decide)
  have h2 := ProfileSecondRow.tableCheck.restrict_join (B := ProfileRowsTwoThree.block)
    (m := 1) ha h4 (by decide)
  refine ⟨h8, ?_, h4, h2⟩
  unfold ProfileRowsSixSeven.table at h8
  rw [ProfileRowsSixSeven.rows_eq] at h8
  exact ProfileRowsFourFive.tableCheck.restrict_join (B := ProfileRowsSixSeven.block)
    (m := 5) ha h8 (by decide)

theorem exists_ten_steps (ha : IsCosineRoot a) :
    ∃ V Y, IsProfileTable a 10 table V Y ∧ EarlierTables a V Y ∧
      IsProfileEntry (fun c => V c (profileTime a 9)) (fun c => Y c (profileTime a 9))
        data8.nextV.real data8.nextZ.real ∧
      IsProfileEntry (fun c => V c (profileTime a 10)) (fun c => Y c (profileTime a 10))
        data9.nextV.real data9.nextZ.real ∧
      dist (V profileRef (profileTime a 9)) data8.nextV.real.center < 1 / 10 ^ 17 ∧
      dist (V profileRef (profileTime a 10)) data9.nextV.real.center < 1 / 10 ^ 17 := by
  obtain ⟨V, Y, ht, h8, step⟩ := ProfileRatRow.TableCheck.assemble_join
    (B := block) (m := 7) tableCheck ProfileRowsSixSeven.tableCheck ha (by decide)
  obtain ⟨e9, err9⟩ := step 8 le_rfl (by decide)
  obtain ⟨e10, err10⟩ := step 9 (by decide) (by decide)
  exact ⟨V, Y, ht, earlier_tables ha h8, e9, e10, err9, err10⟩

end DelaunayDirect.EndRegions.ProfileRowsEightNine
