module

public import DelaunayDirect.WeakPrice.Repair.RoundingExp
public import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace DelaunayDirect.WeakPrice.Repair

theorem one_sub_tanh_eq_div (x : ℝ) :
    1 - Real.tanh x = 2 / (Real.exp (2 * x) + 1) := by
  have h := isSign_one.inv_sign_gap_tanh x
  rw [one_mul, one_mul, add_comm] at h
  rw [← inv_inv (1 - Real.tanh x), h, inv_div]

theorem tanh_eq_exp_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [← sub_sub_cancel 1 (Real.tanh x), one_sub_tanh_eq_div, one_sub_div (by positivity)]
  congr 1
  ring

theorem abs_exp_ratio_sub_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    |(p - 1) / (p + 1) - (q - 1) / (q + 1)| ≤ |p - q| / 2 := by
  have hp' : 0 < p + 1 := by linarith
  have hq' : 0 < q + 1 := by linarith
  have hd : 4 ≤ (p + 1) * (q + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
  rw [div_sub_div _ _ hp'.ne' hq'.ne',
    show (p - 1) * (q + 1) - (p + 1) * (q - 1) = 2 * (p - q) by ring,
    abs_div, abs_mul, abs_of_pos (mul_pos hp' hq'), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd).trans_eq (by ring)

theorem abs_signRat_le_one (u : ℚ) : |(SignType.sign u : ℚ)| ≤ 1 := by
  cases SignType.sign u <;> norm_num

theorem abs_signed_sub_tanh_le (u a : ℚ) :
    |(((SignType.sign u : ℚ) * a : ℚ) : ℝ) - Real.tanh u| ≤
      |(a : ℝ) - Real.tanh (|(u : ℝ)|)| := by
  have h : ((SignType.sign u : ℚ) : ℝ) * Real.tanh |(u : ℝ)| = Real.tanh u := by
    rw [← Rat.cast_abs]
    conv_rhs => rw [← sign_mul_abs u, Rat.cast_mul]
    cases SignType.sign u <;> simp
  rw [Rat.cast_mul, ← h, ← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast abs_signRat_le_one u)

namespace Level

variable (l : Level) {u q : ℚ}

theorem sign_tanh_error_le (hu : 32 * (l.b : ℚ) ≤ |u|) :
    |((SignType.sign u : ℚ) : ℝ) - Real.tanh u| ≤ 2 * Real.exp (-(64 * l.b)) := by
  have hu' : 32 * (l.b : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast hu
  have hs := abs_signed_sub_tanh_le u 1
  rw [mul_one, Rat.cast_one, abs_of_pos (sub_pos.mpr (Real.tanh_lt_one _)),
    one_sub_tanh_eq_div] at hs
  rw [Real.exp_neg, ← div_eq_mul_inv]
  refine hs.trans (div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) ?_)
  exact (Real.exp_le_exp.mpr (by linarith only [hu'] : 64 * (l.b : ℝ) ≤
    2 * |(u : ℝ)|)).trans (le_add_of_nonneg_right zero_le_one)

theorem two_mul_exp_neg_lt_eighth_h :
    2 * Real.exp (-(64 * l.b)) < l.h / 8 := by
  have he : (2 : ℝ) ^ (64 * l.b) ≤ Real.exp (64 * l.b) := by
    refine (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le (64 * l.b)).trans_eq ?_
    rw [← Real.exp_natCast_mul, mul_one]
    push_cast
    rfl
  rw [Real.exp_neg, ← div_eq_mul_inv, h, l.ε_pow_eq_inv_pow, ← one_div, div_div]
  refine (div_le_div_of_nonneg_left zero_le_two (by positivity) he).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : (2 : ℝ) ^ (48 * l.b + 4) < 2 ^ (64 * l.b) := by
    apply pow_lt_pow_right₀ (by norm_num)
    have := l.large
    omega
  rw [pow_add] at hp
  linarith

def tanhApproxRat (u : ℚ) : ℚ :=
  (SignType.sign u : ℚ) * (if |u| < 32 * (l.b : ℚ) then
    let p := l.expSumRat (2 * |u|)
    (p - 1) / (p + 1)
  else 1)

theorem tanhApproxRat_of_ge (hu : 32 * (l.b : ℚ) ≤ |u|) :
    l.tanhApproxRat u = (SignType.sign u : ℚ) := by
  simp [tanhApproxRat, hu.not_gt]

theorem abs_tanhApproxRat_le_one (u : ℚ) : |l.tanhApproxRat u| ≤ 1 := by
  rw [tanhApproxRat, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_signRat_le_one u)).trans ?_
  split
  · have hp := l.one_le_expSumRat (by positivity : 0 ≤ 2 * |u|)
    have hd : 0 < l.expSumRat (2 * |u|) + 1 := by linarith
    rw [abs_div, abs_of_nonneg (sub_nonneg.mpr hp), abs_of_pos hd, div_le_iff₀ hd]
    linarith
  · simp

theorem tanhApproxRat_error_lt_of_lt (hu : |u| < 32 * (l.b : ℚ)) :
    |(l.tanhApproxRat u : ℝ) - Real.tanh u| < l.h / 8 := by
  obtain ⟨⟨hp, hpq⟩, he⟩ := l.expSumRat_two_abs hu
  rw [tanhApproxRat, ite_eq_left hu]
  refine (abs_signed_sub_tanh_le u _).trans_lt ?_
  rw [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one, tanh_eq_exp_ratio]
  exact (abs_exp_ratio_sub_le hp (hp.trans hpq)).trans_lt (by linarith only [he])

theorem tanhApproxRat_error_lt (u : ℚ) :
    |(l.tanhApproxRat u : ℝ) - Real.tanh u| < l.h / 8 := by
  rcases lt_or_ge |u| (32 * (l.b : ℚ)) with hu | hu
  · exact l.tanhApproxRat_error_lt_of_lt hu
  · rw [l.tanhApproxRat_of_ge hu]
    exact (l.sign_tanh_error_le hu).trans_lt l.two_mul_exp_neg_lt_eighth_h

theorem hRat_div_four_eq_inv_pow :
    l.hRat / 4 = ((2 : ℚ) ^ (48 * l.b + 2))⁻¹ := by
  apply Rat.cast_injective (α := ℝ)
  simp [l.h_div_four_eq_inv_pow]

theorem round_mem_roundingIndex (hq : |q| ≤ 1) :
    round (q * 2 ^ (48 * l.b + 2)) ∈ RoundingIndex l := by
  have hm : Monotone (round : ℚ → ℤ) := by
    intro a b hab
    rw [round_eq, round_eq]
    exact Int.floor_mono (by gcongr)
  have h : |q * 2 ^ (48 * l.b + 2)| ≤ ((2 ^ (48 * l.b + 2) : ℤ) : ℚ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (48 * l.b + 2))]
    push_cast
    exact mul_le_of_le_one_left (by positivity) hq
  obtain ⟨lo, hi⟩ := abs_le.mp h
  rw [← Int.cast_neg] at lo
  exact ⟨by simpa only [round_intCast] using hm lo, by simpa only [round_intCast] using hm hi⟩

def nearestIndex (q : ℚ) (hq : |q| ≤ 1) : RoundingIndex l :=
  ⟨round (q * 2 ^ (48 * l.b + 2)), l.round_mem_roundingIndex hq⟩

theorem abs_sub_roundingRat (q : ℚ) (j : RoundingIndex l) :
    |q - roundingRat j| = |q * 2 ^ (48 * l.b + 2) - j.val| * (l.hRat / 4) := by
  rw [roundingRat, sub_div' (by positivity), abs_div,
    abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (48 * l.b + 2)),
    div_eq_mul_inv, l.hRat_div_four_eq_inv_pow]

theorem nearestIndex_error_le (hq : |q| ≤ 1) :
    |roundingRat (l.nearestIndex q hq) - q| ≤ l.hRat / 8 := by
  rw [abs_sub_comm, l.abs_sub_roundingRat]
  calc
    _ ≤ 1 / 2 * (l.hRat / 4) :=
      mul_le_mul_of_nonneg_right (abs_sub_round _) (div_nonneg l.hRat_pos.le (by norm_num))
    _ = _ := by ring

def tanhIndex (u : ℚ) : RoundingIndex l :=
  l.nearestIndex (l.tanhApproxRat u) (l.abs_tanhApproxRat_le_one u)

theorem tanhIndex_error_lt (u : ℚ) :
    |(roundingRat (l.tanhIndex u) : ℝ) - Real.tanh u| < l.h / 4 := by
  have hr : |(roundingRat (l.tanhIndex u) : ℝ) - (l.tanhApproxRat u : ℝ)| ≤ l.h / 8 := by
    rw [← l.cast_hRat]
    exact_mod_cast l.nearestIndex_error_le (l.abs_tanhApproxRat_le_one u)
  refine (abs_sub_le _ (l.tanhApproxRat u : ℝ) _).trans_lt ?_
  linarith only [hr, l.tanhApproxRat_error_lt u]

def roundingIndices (i : Cell l) : RoundingIndex l := l.tanhIndex (centerRat i).2.2

theorem roundingIndices_error_lt (i : Cell l) :
    |(roundingRat (l.roundingIndices i) : ℝ) - Real.tanh (center i).2.2| < l.h / 4 := by
  rw [roundingIndices, ← cast_centerRat_u]
  exact l.tanhIndex_error_lt _

theorem roundingIndices_close : Rounding.IndicesClose l.roundingIndices := by
  intro i
  exact (l.roundingIndices_error_lt i).le.trans (by linarith only [l.h_pos])

noncomputable def rationalRounding : Rounding l :=
  Rounding.ofIndices l.roundingIndices l.roundingIndices_close

end Level

end DelaunayDirect.WeakPrice.Repair
