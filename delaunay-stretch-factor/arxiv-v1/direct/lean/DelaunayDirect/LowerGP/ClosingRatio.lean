module

public import DelaunayDirect.LowerGP.ClosingCount
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.ClosingFan

open Real Set Filter Topology

def lhs (J : ℕ) (b : ℝ) : ℝ := sin b / (J * sin (b / J))

variable {J : ℕ} {b : ℝ}

theorem angle_acute (hb : b ∈ Icc 0.6 0.8) : b ∈ Ioo 0 (π / 2) :=
  ⟨lt_of_lt_of_le (by norm_num) hb.1, hb.2.trans_lt (by linarith only [two_le_pi])⟩

theorem subangle_mem (hJ : 2 ≤ J) (hb : b ∈ Icc 0.6 0.8) : b / J ∈ Ioo 0 b := by
  have hj : (1 : ℝ) < J := Nat.one_lt_cast.mpr hJ
  have h := (angle_acute hb).1
  exact ⟨div_pos h (one_pos.trans hj), div_lt_self h hj⟩

private theorem sin_pos_of_acute {u : ℝ} (hu : u ∈ Ioo 0 (π / 2)) : 0 < sin u :=
  sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans (half_lt_self pi_pos))

theorem denominator_pos (hJ : 2 ≤ J) (hb : b ∈ Icc 0.6 0.8) :
    0 < (J : ℝ) * sin (b / J) := by
  have hd := subangle_mem hJ hb
  exact mul_pos (Nat.cast_pos.mpr (two_pos.trans_le hJ))
    (sin_pos_of_acute ⟨hd.1, hd.2.trans (angle_acute hb).2⟩)

theorem continuousOn_lhs (hJ : 2 ≤ J) : ContinuousOn (lhs J) (Icc 0.6 0.8) := by
  have hd : Continuous (fun x : ℝ => (J : ℝ) * sin (x / J)) :=
    continuous_const.mul (continuous_sin.comp (continuous_id.div_const _))
  exact continuous_sin.continuousOn.div hd.continuousOn fun _ hb => (denominator_pos hJ hb).ne'

private theorem mul_cot_strictAntiOn :
    StrictAntiOn (fun u : ℝ => u * cos u / sin u) (Ioo 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    ((continuous_id.mul continuous_cos).continuousOn.div continuous_sin.continuousOn
      fun _ hu => (sin_pos_of_acute hu).ne') ?_
  intro u hu'
  have hu := interior_subset hu'
  have hs := sin_pos_of_acute hu
  rw [(((hasDerivAt_id' u).fun_mul (hasDerivAt_cos u)).fun_div (hasDerivAt_sin u) hs.ne').deriv]
  refine div_neg_of_neg_of_pos ?_ (pow_pos hs 2)
  calc
    _ = sin u * cos u - u * (sin u ^ 2 + cos u ^ 2) := by ring
    _ < 0 := by
      rw [sin_sq_add_cos_sq, mul_one, sub_neg]
      exact (mul_le_of_le_one_right hs.le (cos_le_one u)).trans_lt (sin_lt hu.1)

theorem deriv_lhs_neg (hJ : 2 ≤ J) (hb : b ∈ Icc 0.6 0.8) : deriv (lhs J) b < 0 := by
  have hj : (0 : ℝ) < J := Nat.cast_pos.mpr (two_pos.trans_le hJ)
  have ha := angle_acute hb
  have hd := subangle_mem hJ hb
  have hu : b / J ∈ Ioo 0 (π / 2) := ⟨hd.1, hd.2.trans ha.2⟩
  have hc := mul_cot_strictAntiOn hu ha hd.2
  rw [div_lt_div_iff₀ (sin_pos_of_acute ha) (sin_pos_of_acute hu)] at hc
  have hder : HasDerivAt (fun x : ℝ => (J : ℝ) * sin (x / J)) (cos (b / J)) b := by
    refine (((hasDerivAt_id' b).div_const (J : ℝ)).sin.const_mul (J : ℝ)).congr_deriv ?_
    rw [mul_left_comm, mul_div_cancel₀ _ hj.ne', mul_one]
  have hp := denominator_pos hJ hb
  unfold lhs
  rw [((hasDerivAt_sin b).fun_div hder hp.ne').deriv]
  refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (pow_pos hp 2)
  apply (mul_lt_mul_iff_right₀ hd.1).mp
  rw [mul_left_comm (cos b), ← mul_assoc, div_mul_cancel₀ _ hj.ne']
  linarith only [hc]

theorem lhs_strictAntiOn (hJ : 2 ≤ J) : StrictAntiOn (lhs J) (Icc 0.6 0.8) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_lhs hJ)
    fun _ hb => deriv_lhs_neg hJ (interior_subset hb)

theorem continuousOn_sin_div :
    ContinuousOn (fun b => sin b / b) (Icc 0.6 0.8) :=
  continuous_sin.continuousOn.div continuousOn_id fun _ hb => (angle_acute hb).1.ne'

theorem sin_div_strictAntiOn :
    StrictAntiOn (fun b => sin b / b) (Icc 0.6 0.8) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuousOn_sin_div ?_
  intro b hb
  have ha := angle_acute (interior_subset hb)
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ha.1, ha.2⟩
  have ht := lt_tan ha.1 ha.2
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  rw [((hasDerivAt_sin b).fun_div (hasDerivAt_id' b) ha.1.ne').deriv, mul_one, mul_comm (cos b)]
  exact div_neg_of_neg_of_pos (sub_neg.mpr ht) (pow_pos ha.1 2)

local notation "den" => ((J : ℝ) * sin (b / J))

theorem denominator_error_mem (hJ : 2 ≤ J) (hb : b ∈ Icc 0.6 0.8) :
    b - den ∈ Ioc 0 (b / (6 * (J : ℝ) ^ 2)) := by
  have hj : (0 : ℝ) < J := Nat.cast_pos.mpr (two_pos.trans_le hJ)
  have hd := (subangle_mem hJ hb).1
  have he := le_of_abs_le (abs_sub_sin_le (b / J))
  rw [abs_of_pos hd] at he
  have hdiff : b - den = J * (b / J - sin (b / J)) := by
    rw [mul_sub, mul_div_cancel₀ _ hj.ne']
  rw [hdiff]
  refine ⟨mul_pos hj (sub_pos.mpr (sin_lt hd)), ?_⟩
  calc
    _ ≤ J * ((b / J) ^ 3 / 6) := mul_le_mul_of_nonneg_left he hj.le
    _ = b ^ 3 / (6 * (J : ℝ) ^ 2) := by
      rw [← mul_div_assoc, pow_succ', ← mul_assoc, mul_div_cancel₀ _ hj.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_of_le_one (angle_acute hb).1.le (hb.2.trans (by norm_num)) (by decide))
      (mul_nonneg (by norm_num) (sq_nonneg _))

theorem half_le_denominator (hJ : 2 ≤ J) (hb : b ∈ Icc 0.6 0.8) : b / 2 ≤ den := by
  have hj : (1 : ℝ) < J := Nat.one_lt_cast.mpr hJ
  have he : b - den ≤ b / 2 := (denominator_error_mem hJ hb).2.trans
    (div_le_div_of_nonneg_left (angle_acute hb).1.le two_pos
      (by linarith only [one_le_pow₀ (n := 2) hj.le]))
  linarith only [he]

theorem lhs_sub_mem (hJ : 2 ≤ J) (hb : b ∈ Icc 0.6 0.8) :
    lhs J b - sin b / b ∈ Ioc 0 (1 / (3 * (J : ℝ) ^ 2)) := by
  have ha := angle_acute hb
  have hp := denominator_pos hJ hb
  have he := denominator_error_mem hJ hb
  have hdiff : lhs J b - sin b / b = sin b / b * ((b - den) / den) := by
    rw [lhs, sub_div, div_self hp.ne', mul_sub, mul_one, ← mul_div_assoc,
      div_mul_cancel₀ _ ha.1.ne']
  rw [hdiff]
  have hd := div_pos he.1 hp
  refine ⟨mul_pos (div_pos (sin_pos_of_acute ha) ha.1) hd, ?_⟩
  refine (mul_le_of_le_one_left hd.le ((div_le_one ha.1).mpr (sin_le ha.1.le))).trans ?_
  rw [div_le_iff₀ hp]
  calc
    _ ≤ b / (6 * (J : ℝ) ^ 2) := he.2
    _ = 1 / (3 * (J : ℝ) ^ 2) * (b / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (half_le_denominator hJ hb)
      (div_nonneg one_pos.le (mul_nonneg (by norm_num) (sq_nonneg _)))

theorem abs_lhs_sub_le (hJ : 2 ≤ J) (hb : b ∈ Icc 0.6 0.8) :
    |lhs J b - sin b / b| ≤ 1 / (3 * (J : ℝ) ^ 2) := by
  obtain ⟨hl, hu⟩ := lhs_sub_mem hJ hb
  rwa [abs_of_pos hl]

theorem eventually_abs_lhs_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ b ∈ Icc 0.6 0.8, |lhs J b - sin b / b| < ε := by
  have ht : Tendsto (fun J : ℕ => 1 / (3 * (J : ℝ) ^ 2)) atTop (𝓝 0) :=
    ((tendsto_const_mul_pow_atTop (by decide : 2 ≠ 0) (by norm_num : (0 : ℝ) < 3)).comp
      tendsto_natCast_atTop_atTop).const_div_atTop 1
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hε)] with J hJ he b hb
  exact (abs_lhs_sub_le hJ hb).trans_lt he

theorem eventually_abs_lhs_count_sub_lt {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L ∈ Icc ℓ 2, ∀ b ∈ Icc 0.6 0.8,
      |lhs (count h L) b - sin b / b| < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_abs_lhs_sub_lt hε)
  filter_upwards [eventually_lt_count hℓ N] with h hc L hL
  exact hN _ (hc L hL).le

end DelaunayDirect.LowerGP.ClosingFan
