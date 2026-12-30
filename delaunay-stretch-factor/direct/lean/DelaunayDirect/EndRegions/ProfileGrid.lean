import DelaunayDirect.EndRegions.ProfilePicard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {a r : ℝ} {i n : ℕ}

def profileTime (a : ℝ) (i : ℕ) := r0_of a + i / 1024

@[simp] lemma profileTime_zero (a : ℝ) : profileTime a 0 = r0_of a := by
  simp [profileTime]

lemma profileTime_succ (a : ℝ) (i : ℕ) :
    profileTime a (i + 1) = profileTime a i + 1 / 1024 := by
  rw [profileTime, profileTime, Nat.cast_add, Nat.cast_one, add_div, add_assoc]

lemma profileTime_strictMono (a : ℝ) : StrictMono (profileTime a) :=
  strictMono_nat_of_lt_succ fun i => by
    rw [profileTime_succ]
    exact lt_add_of_pos_right _ (by norm_num)

lemma r0_le_profileTime (a : ℝ) (i : ℕ) : r0_of a ≤ profileTime a i := by
  simpa only [profileTime_zero] using (profileTime_strictMono a).monotone (Nat.zero_le i)

lemma profileCell_eq (a : ℝ) (i : ℕ) :
    profileCell (profileTime a i) = Icc (profileTime a i) (profileTime a (i + 1)) := by
  rw [profileTime_succ, profileCell]

lemma profileCell_subset (hi : i < n) :
    profileCell (profileTime a i) ⊆ Icc (r0_of a) (profileTime a n) := by
  rw [profileCell_eq]
  exact Icc_subset_Icc (r0_le_profileTime _ _) ((profileTime_strictMono a).monotone hi)

theorem profileTime_last (ha : IsCosineRoot a) :
    profileTime a 1237 < 204 / 100 ∧ 204 / 100 < profileTime a 1238 := by
  have hl : 0.739 < a := by
    by_contra! h
    have hs := sum_lt_cos (x := 0.739) (n := 4) (by norm_num) (by decide) (by decide)
    norm_num [Finset.sum_range_succ] at hs
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [pi_gt_three]) h
    linarith [ha.2.2]
  have hu : a < 0.7395 := by
    by_contra! h
    have hc := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [ha.2.1, pi_gt_three]) h
    linarith [ha.2.2, cos_le_one_sub_sq_div_two_add_pow_four 0.7395]
  norm_num [profileTime, r0_of, P_pi2]
  constructor <;> linarith [pi_gt_d4, pi_lt_d4]

lemma profileTime_mem_iff (ha : IsCosineRoot a) :
    profileTime a i ∈ domExt a ↔ i < 1238 := by
  obtain ⟨hl, hu⟩ := profileTime_last ha
  constructor
  · exact fun h => (profileTime_strictMono a).lt_iff_lt.mp (h.2.trans_lt hu)
  · exact fun h => ⟨r0_le_profileTime _ _,
      ((profileTime_strictMono a).monotone (show i ≤ 1237 from Nat.le_of_lt_succ h)).trans hl.le⟩

def profileCellIndex (n : ℕ) (x : ℝ) := min (n - 1) ⌊x⌋₊

lemma profileCellIndex_lt (hn : 0 < n) (x : ℝ) : profileCellIndex n x < n :=
  (min_le_left _ _).trans_lt (Nat.sub_lt hn Nat.one_pos)

lemma profileCellIndex_mem (hn : 0 < n) (hr : r ∈ Icc (r0_of a) (profileTime a n)) :
    r ∈ profileCell (profileTime a (profileCellIndex n ((r - r0_of a) * 1024))) := by
  let x := (r - r0_of a) * 1024
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hr.1) (by norm_num)
  have hl : (profileCellIndex n x : ℝ) ≤ x :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx)
  have hu : x ≤ (profileCellIndex n x : ℝ) + 1 := by
    unfold profileCellIndex
    rw [Nat.cast_min, ← min_add_add_right]
    refine le_min ?_ (Nat.lt_floor_add_one x).le
    rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    unfold x
    linarith only [show r ≤ r0_of a + n / 1024 from hr.2]
  change r ∈ Icc (r0_of a + (profileCellIndex n x : ℝ) / 1024)
    (r0_of a + (profileCellIndex n x : ℝ) / 1024 + 1 / 1024)
  unfold x at hl hu ⊢
  constructor <;> linarith only [hl, hu]

end DelaunayDirect.EndRegions
