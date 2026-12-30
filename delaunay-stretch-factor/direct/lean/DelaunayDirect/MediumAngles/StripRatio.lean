module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect.MediumAngles

open Real Set

noncomputable section

def stripCap : ℝ := 108 / 100

def sincRatio (s d : ℝ) : ℝ := (1 - sinc s) * sinc d / ((1 + sinc d) * sinc s)

variable {s d : ℝ}

theorem stripCap_lt_pi_div_two : stripCap < π / 2 := by
  unfold stripCap
  linarith only [pi_gt_d4]

theorem strip_lt_pi (hs : s ∈ Icc 0 stripCap) : s < π :=
  hs.2.trans_lt (stripCap_lt_pi_div_two.trans (half_lt_self pi_pos))

theorem strip_sinc_pos (hs : s ∈ Icc 0 stripCap) : 0 < sinc s :=
  sinc_pos (by rw [abs_of_nonneg hs.1]; exact strip_lt_pi hs)

theorem sincRatio_den_pos (hs : s ∈ Icc 0 stripCap) (hd : d ∈ Icc 0 stripCap) :
    0 < (1 + sinc d) * sinc s :=
  mul_pos (add_pos one_pos (strip_sinc_pos hd)) (strip_sinc_pos hs)

theorem sincRatio_nonneg (hs : s ∈ Icc 0 stripCap) (hd : d ∈ Icc 0 stripCap) :
    0 ≤ sincRatio s d :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (sinc_le_one s)) (strip_sinc_pos hd).le)
    (sincRatio_den_pos hs hd).le

theorem self_mul_sinc (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]

theorem sincRatio_eq (hs : s ∈ Icc 0 stripCap) (hd : d ∈ Icc 0 stripCap)
    (he : d + sin d = s - sin s) : sincRatio s d = sin d / sin s := by
  rcases hs.1.eq_or_lt with rfl | h
  · simp [sincRatio]
  have hp := sin_pos_of_pos_of_lt_pi h (strip_lt_pi hs)
  have hf : d * (1 + sinc d) = s * (1 - sinc s) := by
    rw [mul_add, mul_sub, mul_one, mul_one, self_mul_sinc, self_mul_sinc, he]
  rw [sincRatio, div_eq_div_iff (sincRatio_den_pos hs hd).ne' hp.ne',
    ← self_mul_sinc s, ← self_mul_sinc d]
  calc
    _ = s * (1 - sinc s) * (sinc d * sinc s) := by ring
    _ = _ := by rw [← hf]; ring

end

end DelaunayDirect.MediumAngles
