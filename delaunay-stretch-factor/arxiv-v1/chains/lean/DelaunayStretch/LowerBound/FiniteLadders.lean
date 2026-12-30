module

public import DelaunayStretch.LowerBound.TaggedMetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Set Filter Calibration
open scoped Topology

variable (R : ODERootData) {n i : ℕ} {ε : ℝ}

theorem cycleWidth_lt_geometric (n : ℕ) : R.cycleWidth n < (1 / 20 : ℝ) ^ n := by
  have h := (R.cycleWidth_mem 0).2
  rw [R.cycleWidth_zero] at h
  rw [ODERootData.cycleWidth]
  exact (mul_lt_of_lt_one_left (pow_pos R.railRepeat_nextWidth.1 n) h).trans_le
    (pow_le_pow_left₀ R.railRepeat_nextWidth.1.le
      (R.railRepeat_nextWidth.2.trans R.ratio_mem.2).le n)

theorem tendsto_ratio_error_bound :
    Tendsto (fun n : ℕ => (12 : ℝ) * (1 / 20) ^ n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (by norm_num)).const_mul 12

theorem exists_ladder_index (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ 12 * (1 / 20) ^ n < ε / 2 :=
  ((eventually_ge_atTop 2).and
    (tendsto_ratio_error_bound.eventually (Iio_mem_nhds (half_pos hε)))).exists

def ladderIndex (hε : 0 < ε) : ℕ := Nat.find (exists_ladder_index hε)

theorem ladderIndex_isLeast (hε : 0 < ε) :
    IsLeast {n : ℕ | 2 ≤ n ∧ 12 * (1 / 20) ^ n < ε / 2} (ladderIndex hε) :=
  ⟨Nat.find_spec (exists_ladder_index hε),
    fun _ hn => Nat.find_min' (exists_ladder_index hε) hn⟩

variable {R} (C : LowerNumericCertificate R)
include C

theorem frozen_ratio_bounds (n : ℕ) :
    frozenRatio R n ∈ Ioo (R.U_star - 12 * (1 / 20) ^ n) R.U_star := by
  obtain ⟨hl, hu⟩ := frozen_ratio_mem_width C n
  have hw := mul_lt_mul_of_pos_left (cycleWidth_lt_geometric R n) (by norm_num : (0 : ℝ) < 12)
  exact ⟨(sub_lt_sub_left hw _).trans hl, hu⟩

theorem frozen_ratio_at_ladderIndex (hε : 0 < ε) :
    R.U_star - ε / 2 < frozenRatio R (ladderIndex hε) :=
  (sub_lt_sub_left (ladderIndex_isLeast hε).1.2 _).trans (frozen_ratio_bounds C _).1

theorem twoWingChain_ratio (n : ℕ) :
    (twoWingChain C n).P / (twoWingChain C n).L = frozenRatio R n := by
  rw [twoWingChain_P, twoWingChain_L, frozenRatio]

theorem twoWingChain_ratio_bounds (n : ℕ) :
    (twoWingChain C n).P / (twoWingChain C n).L ∈
      Ioo (R.U_star - 12 * (1 / 20) ^ n) R.U_star := by
  rw [twoWingChain_ratio]
  exact frozen_ratio_bounds C n

theorem twoWingChain_ratio_at_ladderIndex (hε : 0 < ε) :
    R.U_star - ε / 2 <
      (twoWingChain C (ladderIndex hε)).P / (twoWingChain C (ladderIndex hε)).L := by
  rw [twoWingChain_ratio]
  exact frozen_ratio_at_ladderIndex C hε

theorem cycle_angles (j : Fin n) {θ : ℝ} (hi : i < (cycleMesh R j).count)
    (hθ : θ ∈ Icc ((cycleMesh R j).node i) ((cycleMesh R j).node (i + 1))) :
    railShortAngle θ ((cycleMesh R j).control i θ) ∈ Ioo (0.27 : ℝ) 0.34 ∧
      railLongAngle θ ((cycleMesh R j).control i θ) ∈ Ioo (0.87 : ℝ) 1.10 :=
  C.repeat_angles ((cycleMesh R j).cell_subset hi hθ) ((cycleMesh R j).angle_error C hi hθ).le

end DelaunayStretch.LowerBound
