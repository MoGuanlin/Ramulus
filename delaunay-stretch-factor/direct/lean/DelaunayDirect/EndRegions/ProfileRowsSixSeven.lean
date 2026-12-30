import DelaunayDirect.EndRegions.ProfileRowSeven
import DelaunayDirect.EndRegions.ProfileRowSix
import DelaunayDirect.EndRegions.ProfileRowsFourFive

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRowsSixSeven

open DirectModel ProfileRows

def block := ProfileRatRow.pair row6 row7 6 data7.nextV data7.nextZ

theorem blockChecks : ProfileRatRow.Checks block 6 8 224 :=
  ProfileRatRow.Check.pair (B := row7) check6 check7

def fourToEight := ProfileRatRow.join ProfileRowsFourFive.block block 6

theorem fourToEightChecks : ProfileRatRow.Checks fourToEight 4 8 224 :=
  ProfileRowsFourFive.blockChecks.join blockChecks rfl rfl

def rows := ProfileRatRow.join ProfileRowsTwoThree.rows fourToEight 4

theorem rows_eq : rows = ProfileRatRow.join ProfileRowsFourFive.rows block 6 :=
  (ProfileRatRow.join_assoc ProfileRowsTwoThree.rows ProfileRowsFourFive.block block
    (show 4 ≤ 6 by decide)).symm

theorem checks : ProfileRatRow.Checks rows 0 8 224 := by
  rw [rows_eq]
  exact ProfileRowsFourFive.checks.join blockChecks rfl rfl

theorem tableCheck : ProfileRatRow.TableCheck rows 8 224 :=
  checks.table (by decide) le_rfl le_rfl

def table (i : ℕ) := (rows i).real

theorem widths (i : ℕ) (hi : i < 8) : (table (i + 1)).v.radius < 1 / 10 ^ 17 :=
  checks.widths i (Nat.zero_le i) hi

variable {a : ℝ}

theorem table_test (ha : IsCosineRoot a) : IsProfileTableTest a 8 table :=
  tableCheck.test ha

theorem exists_eight_steps (ha : IsCosineRoot a) :
    ∃ V Y, IsProfileTable a 8 table V Y ∧
      IsProfileTable a 6 ProfileRowsFourFive.table V Y ∧
      IsProfileTable a 4 ProfileRowsTwoThree.table V Y ∧
      IsProfileTable a 2 ProfileSecondRow.table V Y ∧
      IsProfileEntry (fun c => V c (profileTime a 7)) (fun c => Y c (profileTime a 7))
        data6.nextV.real data6.nextZ.real ∧
      IsProfileEntry (fun c => V c (profileTime a 8)) (fun c => Y c (profileTime a 8))
        data7.nextV.real data7.nextZ.real ∧
      dist (V profileRef (profileTime a 7)) data6.nextV.real.center < 1 / 10 ^ 17 ∧
      dist (V profileRef (profileTime a 8)) data7.nextV.real.center < 1 / 10 ^ 17 := by
  have joined := tableCheck
  rw [rows_eq] at joined
  obtain ⟨V, Y, ht, h6, step⟩ := ProfileRatRow.TableCheck.assemble_join
    (B := block) (m := 5) joined ProfileRowsFourFive.tableCheck ha (by decide)
  rw [← rows_eq] at ht
  have h4 := ProfileRowsTwoThree.tableCheck.restrict_join (B := fourToEight)
    (m := 3) ha ht (by decide)
  have h2 := ProfileSecondRow.tableCheck.restrict_join (B := ProfileRowsTwoThree.block)
    (m := 1) ha h4 (by decide)
  obtain ⟨e7, err7⟩ := step 6 le_rfl (by decide)
  obtain ⟨e8, err8⟩ := step 7 (by decide) (by decide)
  exact ⟨V, Y, ht, h6, h4, h2, e7, e8, err7, err8⟩

end DelaunayDirect.EndRegions.ProfileRowsSixSeven
