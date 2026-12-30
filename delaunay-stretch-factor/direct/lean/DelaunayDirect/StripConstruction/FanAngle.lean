module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set

structure Fan (n : ℕ) where
  hn : 4 ≤ n
  b : ℝ
  hb : b ∈ Ioo (7 / 10 : ℝ) (75 / 100)
  balance : n * sin (b / n) = cos b

namespace Fan

variable {n : ℕ}

private theorem upper_sign {N : ℝ} (hN : 4 ≤ N) :
    cos (75 / 100) < N * sin (75 / 100 / N) := by
  have h : 0 < N := by linarith
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (75 / 100 / 4 : ℝ) ∈ Icc 0 π from ⟨by norm_num, by linarith [pi_gt_three]⟩)
    (left_mem_Icc.mpr pi_pos.le) (show 0 ≤ 4 / N by positivity)
    (sub_nonneg.mpr ((div_le_one h).mpr hN)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at hc
  rw [show 4 / N * (75 / 100 / 4) = 75 / 100 / N by ring, div_mul_eq_mul_div] at hc
  linarith [(div_le_iff₀ h).mp hc, sin_gt_sub_cube (show (0 : ℝ) < 75 / 100 / 4 by norm_num),
    cos_le_one_sub_sq_div_two_add_pow_four (75 / 100)]

theorem angle_existsUnique (hn : 4 ≤ n) :
    ∃! b : ℝ, b ∈ Ioo (7 / 10 : ℝ) (75 / 100) ∧ n * sin (b / n) = cos b := by
  have hn4 : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let f (b : ℝ) := n * sin (b / n) - cos b
  have hmono : StrictMonoOn f (Ioo (7 / 10) (75 / 100)) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := by linarith [ha.1]
    have hbπ : b ≤ π / 2 := by linarith [hb.2, pi_gt_three]
    have hsin := sin_lt_sin_of_lt_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans (div_nonneg ha0 hn0.le))
      ((div_le_self (ha0.trans hab.le) (by linarith : 1 ≤ (n : ℝ))).trans hbπ)
      (div_lt_div_of_pos_right hab hn0)
    exact sub_lt_sub (mul_lt_mul_of_pos_left hsin hn0)
      (cos_lt_cos_of_nonneg_of_le_pi_div_two ha0 hbπ hab)
  have hlo : f (7 / 10) < 0 := by
    have hs := mul_lt_mul_of_pos_left (sin_lt (show 0 < 7 / 10 / (n : ℝ) by positivity)) hn0
    rw [mul_div_cancel₀ _ hn0.ne'] at hs
    unfold f
    linarith [one_sub_sq_div_two_le_cos (x := 7 / 10)]
  have hhi : 0 < f (75 / 100) := sub_pos.mpr (upper_sign hn4)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨b, hb, he⟩ := intermediate_value_Ioo (by norm_num : (7 : ℝ) / 10 ≤ 75 / 100)
    hf.continuousOn (show 0 ∈ Ioo _ _ from ⟨hlo, hhi⟩)
  exact ⟨b, ⟨hb, sub_eq_zero.mp he⟩, fun a ha =>
    hmono.injOn ha.1 hb ((sub_eq_zero.mpr ha.2).trans he.symm)⟩

def ofSize (hn : 4 ≤ n) : Fan n :=
  let h := (angle_existsUnique hn).exists
  ⟨hn, h.choose, h.choose_spec.1, h.choose_spec.2⟩

variable (F : Fan n)

def u : ℝ := F.b / n

include F in
theorem n_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) F.hn)

theorem u_pos : 0 < F.u := div_pos (by linarith [F.hb.1]) F.n_pos

theorem n_mul_u : n * F.u = F.b := mul_div_cancel₀ _ F.n_pos.ne'

theorem error {a : ℝ} (ha : 7 / 10 < a ∧ a < 75 / 100 ∧ cos a = a) :
    0 < F.b - a ∧ F.b - a < (71 / 1000) / (n : ℝ) ^ 2 := by
  have hc : cos F.b < F.b :=
    F.balance.symm.trans_lt ((mul_lt_mul_of_pos_left (sin_lt F.u_pos) F.n_pos).trans_eq F.n_mul_u)
  have hlt : a < F.b := by
    by_contra! h
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith [F.hb.1])
      (by linarith [ha.2.1, pi_gt_three]) h
    linarith [ha.2.2]
  have hcos := cos_lt_cos_of_nonneg_of_le_pi (by linarith [ha.1])
    (by linarith [F.hb.2, pi_gt_three]) hlt
  have hs := mul_lt_mul_of_pos_left (sin_gt_sub_cube F.u_pos) F.n_pos
  rw [show (n : ℝ) * sin F.u = cos F.b from F.balance, mul_sub, F.n_mul_u] at hs
  refine ⟨sub_pos.mpr hlt, lt_trans (b := (n : ℝ) * (F.u ^ 3 / 6)) ?_ ?_⟩
  · linarith [ha.2.2]
  · have hn := F.n_pos
    unfold u
    field_simp
    linarith [pow_lt_pow_left₀ F.hb.2 (by linarith [F.hb.1]) (by decide : 3 ≠ 0)]

end Fan
end DelaunayDirect.StripConstruction
