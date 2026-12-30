import DelaunayDirect.EndRegions.ProfileRowEleven
import DelaunayDirect.EndRegions.ProfileRowTen
import DelaunayDirect.EndRegions.ProfileRowsEightNine

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRowsTenEleven

open DirectModel ProfileRows

abbrev SecondIntersection (R : ProfileRatRow) (δ : ℚ) : Prop :=
  let P := R.pt 1
  let Q := R.pt 2
  let J := ProfileRatInterval.newtonImage P (R.residual 1) (R.curvature 1)
  P.fst < Q.fst ∧ Q.fst ≤ J.fst ∧ J.fst < P.snd ∧
    0 < δ ∧ Q.snd = P.snd + δ ∧ Q.snd < J.snd

theorem second_intersections :
    SecondIntersection row10 (1 / 2 ^ 40) ∧ SecondIntersection row11 (3 / 2 ^ 41) := by
  constructor <;> decide +kernel

def block := ProfileRatRow.pair row10 row11 10 data11.nextV data11.nextZ

theorem blockChecks : ProfileRatRow.Checks block 10 12 224 :=
  ProfileRatRow.Check.pair (B := row11) check10 check11

def eightToTwelve := ProfileRatRow.join ProfileRowsEightNine.block block 10

theorem eightToTwelveChecks : ProfileRatRow.Checks eightToTwelve 8 12 224 :=
  ProfileRowsEightNine.blockChecks.join blockChecks rfl rfl

def rows := ProfileRatRow.join ProfileRowsSixSeven.rows eightToTwelve 8

theorem rows_eq : rows = ProfileRatRow.join ProfileRowsEightNine.rows block 10 :=
  (ProfileRatRow.join_assoc ProfileRowsSixSeven.rows ProfileRowsEightNine.block block
    (show 8 ≤ 10 by decide)).symm

theorem checks : ProfileRatRow.Checks rows 0 12 224 := by
  rw [rows_eq]
  exact ProfileRowsEightNine.checks.join blockChecks rfl rfl

theorem tableCheck : ProfileRatRow.TableCheck rows 12 224 :=
  checks.table (by decide) le_rfl le_rfl

def table (i : ℕ) := (rows i).real

theorem widths (i : ℕ) (hi : i < 12) : (table (i + 1)).v.radius < 1 / 10 ^ 17 :=
  checks.widths i (Nat.zero_le i) hi

variable {a : ℝ}

theorem table_test (ha : IsCosineRoot a) : IsProfileTableTest a 12 table :=
  tableCheck.test ha

theorem through_eight (ha : IsCosineRoot a) {V Y : ℝ → ℝ → ℝ}
    (ht : IsProfileTable a 12 table V Y) : ProfileRowsEightNine.EarlierTables a V Y :=
  ProfileRowsEightNine.earlier_tables ha (ProfileRowsSixSeven.tableCheck.restrict_join
    (B := eightToTwelve) (m := 7) ha ht (by decide))

theorem exists_twelve_steps (ha : IsCosineRoot a) :
    ∃ V Y, IsProfileTable a 12 table V Y ∧
      IsProfileTable a 10 ProfileRowsEightNine.table V Y ∧
      ProfileRowsEightNine.EarlierTables a V Y ∧
      IsProfileEntry (fun c => V c (profileTime a 11)) (fun c => Y c (profileTime a 11))
        data10.nextV.real data10.nextZ.real ∧
      IsProfileEntry (fun c => V c (profileTime a 12)) (fun c => Y c (profileTime a 12))
        data11.nextV.real data11.nextZ.real ∧
      dist (V profileRef (profileTime a 11)) data10.nextV.real.center < 1 / 10 ^ 17 ∧
      dist (V profileRef (profileTime a 12)) data11.nextV.real.center < 1 / 10 ^ 17 := by
  have joined := tableCheck
  rw [rows_eq] at joined
  obtain ⟨V, Y, ht, h10, step⟩ := ProfileRatRow.TableCheck.assemble_join
    (B := block) (m := 9) joined ProfileRowsEightNine.tableCheck ha (by decide)
  rw [← rows_eq] at ht
  obtain ⟨e11, err11⟩ := step 10 le_rfl (by decide)
  obtain ⟨e12, err12⟩ := step 11 (by decide) (by decide)
  exact ⟨V, Y, ht, h10, through_eight ha ht, e11, e12, err11, err12⟩

end DelaunayDirect.EndRegions.ProfileRowsTenEleven
