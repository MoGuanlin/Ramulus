module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

public section

namespace DelaunayDirect.WordTransfer

open Real Set

variable {b : ℝ}

theorem strictMonoOn_returnSum (hb : 0 < b) :
    StrictMonoOn (fun r => sin (b + r) + sin r) (Icc 0 (π / 2 - b)) := by
  intro r hr s hs hrs
  have hr₀ := hr.1
  have hs₁ := hs.2
  exact add_lt_add
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (add_lt_add_right hrs b))
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hrs)

theorem return_den_pos (hb : b ∈ Ioc 0 (106 / 100)) : 0 < 2 * cos (b / 2) := by
  apply mul_pos zero_lt_two
  apply cos_pos_of_mem_Ioo
  constructor <;> linarith [hb.1, hb.2, pi_gt_d4]

theorem return_argument_bounds (hb : b ∈ Ioc 0 (106 / 100)) :
    sin (b / 2) < b / (2 * cos (b / 2)) ∧ b / (2 * cos (b / 2)) < cos (b / 2) := by
  have hden := return_den_pos hb
  have hend : b < 1 + cos b := by
    have hsq := pow_le_pow_left₀ hb.1.le hb.2 2
    linarith only [hb.2, hsq, one_sub_sq_div_two_le_cos (x := b)]
  have hsin := sin_two_mul (b / 2)
  have hcos := cos_two_mul (b / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hsin hcos
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor
  · linarith only [hsin, sin_lt hb.1]
  · linarith only [hcos, hend]

theorem return_argument_mem (hb : b ∈ Ioc 0 (106 / 100)) :
    b / (2 * cos (b / 2)) ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := return_argument_bounds hb
  exact ⟨(neg_one_le_sin _).trans_lt hl, hu.trans_le (cos_le_one _)⟩

theorem return_arcsin_bounds (hb : b ∈ Ioc 0 (106 / 100)) :
    b / 2 < arcsin (b / (2 * cos (b / 2))) ∧
    arcsin (b / (2 * cos (b / 2))) < π / 2 - b / 2 := by
  have ha := Ioo_subset_Icc_self (return_argument_mem hb)
  have hlo : b / 2 ∈ Icc (-(π / 2)) (π / 2) := by
    constructor <;> linarith [hb.1, hb.2, pi_gt_d4]
  have hhi : π / 2 - b / 2 ∈ Icc (-(π / 2)) (π / 2) := by
    constructor <;> linarith [hb.1, hb.2, pi_gt_d4]
  rw [lt_arcsin_iff_sin_lt hlo ha, arcsin_lt_iff_lt_sin ha hhi, sin_pi_div_two_sub]
  exact return_argument_bounds hb

theorem differentiableAt_return_arcsin (hb : b ∈ Ioc 0 (106 / 100)) :
    DifferentiableAt ℝ (fun t => arcsin (t / (2 * cos (t / 2)))) b := by
  have ha := return_argument_mem hb
  have hid := differentiableAt_id (𝕜 := ℝ) (x := b)
  have harg := hid.fun_div (((hid.div_const 2).cos).const_mul 2) (return_den_pos hb).ne'
  have h := (differentiableAt_arcsin.mpr ⟨ha.1.ne', ha.2.ne⟩).comp b harg
  exact h

end DelaunayDirect.WordTransfer
