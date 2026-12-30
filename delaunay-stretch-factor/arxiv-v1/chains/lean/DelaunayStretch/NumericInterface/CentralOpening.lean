module

public import DelaunayStretch.NumericInterface.OpeningDerivatives
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import DelaunayStretch.NumericInterface.Continuation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real Set
open scoped ContDiff

variable {r a b : ℝ}

def centerU (r : ℝ) : ℝ :=
  Function.invFunOn openingB (Icc 0 (π / 2)) (1 - r ^ 2) / 2

theorem centerU_eq (hr : r ∈ Icc (0 : ℝ) 1) :
    centerU r = opening (openingRatio r) / 2 := by
  rw [centerU, ← openingB_opening_ratio hr,
    strictMonoOn_openingB.injOn.leftInvOn_invFunOn (opening_mem (openingRatio_mem hr))]

theorem two_mul_centerU_eq (hr : |r| ≤ 1) :
    2 * centerU r = opening (openingRatio |r|) := by
  have h : centerU |r| = centerU r := by rw [centerU, centerU, sq_abs]
  rw [← h, centerU_eq ⟨abs_nonneg _, hr⟩, mul_div_cancel₀ _ two_ne_zero]

theorem centerU_zero_eq : centerU 0 = opening 1 / 2 := by
  simp [centerU_eq (by simp : (0 : ℝ) ∈ Icc 0 1), openingRatio]

theorem openingB_two_mul_centerU (hr : |r| ≤ 1) :
    openingB (2 * centerU r) = 1 - r ^ 2 := by
  rw [two_mul_centerU_eq hr, openingB_opening_ratio ⟨abs_nonneg _, hr⟩, sq_abs]

theorem two_mul_centerU_mem (hr : |r| ≤ 1) : 2 * centerU r ∈ Ico 0 (π / 2) := by
  rw [two_mul_centerU_eq hr]
  have hy := openingRatio_mem ⟨abs_nonneg _, hr⟩
  exact ⟨(opening_mem hy).1, opening_lt_pi_div_two hy⟩

theorem two_mul_centerU_mem_Ioo (hr : |r| < 1) : 2 * centerU r ∈ Ioo 0 (π / 2) := by
  refine ⟨?_, (two_mul_centerU_mem hr.le).2⟩
  rw [two_mul_centerU_eq hr.le]
  exact opening_pos ⟨div_pos (sub_pos.mpr hr) (by positivity),
    (openingRatio_mem ⟨abs_nonneg _, hr.le⟩).2⟩

theorem centerU_mem_bracket (hr : |r| ≤ 1) (ha : a ∈ Icc 0 (π / 2))
    (hb : b ∈ Icc 0 (π / 2)) (hl : openingB a < 1 - r ^ 2) (hu : 1 - r ^ 2 < openingB b) :
    centerU r ∈ Ioo (a / 2) (b / 2) := by
  have hw := Ico_subset_Icc_self (two_mul_centerU_mem hr)
  rw [← openingB_two_mul_centerU hr] at hl hu
  exact ⟨(div_lt_iff₀' zero_lt_two).mpr ((strictMonoOn_openingB.lt_iff_lt ha hw).mp hl),
    (lt_div_iff₀' zero_lt_two).mpr ((strictMonoOn_openingB.lt_iff_lt hw hb).mp hu)⟩

theorem centerU_initial_bracket (hr : |r| ≤ 1 / 5) :
    openingB 1.45 < 1 - r ^ 2 ∧ 1 - r ^ 2 < openingB 1.49 := by
  constructor
  · have hx : π / 2 - 1.45 ∈ Ioo (0.12 : ℝ) 0.125 :=
      ⟨by linarith [pi_gt_d2], by linarith [pi_lt_d2]⟩
    have hpos : 0 < π / 2 - 1.45 := by linarith [hx.1]
    have hc : 0.119 < cos 1.45 := by
      rw [← sin_pi_div_two_sub]
      linarith only [hx.1, sin_gt_sub_cube hpos, pow_le_pow_left₀ hpos.le hx.2.le 3]
    have hs : 0.992 < sin 1.45 := by
      rw [← cos_pi_div_two_sub]
      linarith only [one_sub_sq_div_two_le_cos (x := π / 2 - 1.45),
        pow_le_pow_left₀ hpos.le hx.2.le 2]
    have hr₂ := sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2
    refine lt_of_lt_of_le ?_ (sub_le_sub_left hr₂ 1)
    rw [openingB, sinc_of_ne_zero (by norm_num), div_pow, cos_sq, mul_div_cancel₀ _ two_ne_zero,
      div_lt_iff₀ (by linarith only [hc]), sub_lt_comm, lt_div_iff₀ (by norm_num)]
    linarith only [hc, pow_le_pow_left₀ (by norm_num) hs.le 2]
  · have hc : cos 1.49 < 0.085 := by
      rw [← sin_pi_div_two_sub]
      exact (sin_lt (by linarith [pi_gt_three])).trans (by linarith [pi_lt_d2])
    have hw : (1.49 : ℝ) ∈ Icc 0 (π / 2) := ⟨by norm_num, by linarith [pi_gt_three]⟩
    refine (sub_le_self 1 (sq_nonneg r)).trans_lt ?_
    rw [openingB, sinc_of_ne_zero (by norm_num), div_pow,
      lt_div_iff₀ (sq_pos_of_pos (cos_half_pos hw)), cos_sq, mul_div_cancel₀ _ two_ne_zero,
      lt_sub_comm, div_lt_iff₀ (by norm_num)]
    linarith only [hc, sin_sq_le_one 1.49]

inductive CenterBracket (r : ℝ) : ℕ → ℝ → ℝ → Prop
  | initial : CenterBracket r 0 1.45 1.49
  | raiseLeft {n : ℕ} {a b : ℝ} (prev : CenterBracket r n a b)
      (test : openingB ((a + b) / 2) < 1 - r ^ 2) : CenterBracket r (n + 1) ((a + b) / 2) b
  | lowerRight {n : ℕ} {a b : ℝ} (prev : CenterBracket r n a b)
      (test : 1 - r ^ 2 < openingB ((a + b) / 2)) : CenterBracket r (n + 1) a ((a + b) / 2)

theorem CenterBracket.encloses {n : ℕ} (h : CenterBracket r n a b) (hr : |r| ≤ 1 / 5) :
    centerU r ∈ Ioo (a / 2) (b / 2) ∧ b / 2 - a / 2 = 0.02 / 2 ^ n := by
  have mid {x y : ℝ} (hx : x ∈ Icc 0 (π / 2)) (hy : y ∈ Icc 0 (π / 2)) :
      (x + y) / 2 ∈ Icc 0 (π / 2) :=
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  suffices a ∈ Icc 0 (π / 2) ∧ b ∈ Icc 0 (π / 2) ∧ openingB a < 1 - r ^ 2 ∧
      1 - r ^ 2 < openingB b ∧ b / 2 - a / 2 = 0.02 / 2 ^ n by
    obtain ⟨ha, hb, hl, hu, hw⟩ := this
    exact ⟨centerU_mem_bracket (hr.trans (by norm_num)) ha hb hl hu, hw⟩
  induction h with
  | initial =>
    obtain ⟨hl, hu⟩ := centerU_initial_bracket hr
    exact ⟨⟨by norm_num, by linarith [pi_gt_three]⟩, ⟨by norm_num, by linarith [pi_gt_three]⟩,
      hl, hu, by norm_num⟩
  | raiseLeft _ test ih =>
    obtain ⟨ha, hb, _, hu, hw⟩ := ih
    refine ⟨mid ha hb, hb, test, hu, ?_⟩
    rw [pow_succ, div_mul_eq_div_div, ← hw]
    ring
  | lowerRight _ test ih =>
    obtain ⟨ha, hb, hl, _, hw⟩ := ih
    refine ⟨ha, mid ha hb, hl, test, ?_⟩
    rw [pow_succ, div_mul_eq_div_div, ← hw]
    ring

theorem centerU_mem_central (hr : |r| ≤ 1 / 5) : centerU r ∈ Ioo (1.45 / 2) (1.49 / 2) :=
  (CenterBracket.initial.encloses hr).1

theorem strictAntiOn_centerU : StrictAntiOn centerU (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [centerU_eq hx, centerU_eq hy]
  exact div_lt_div_of_pos_right (strictMonoOn_opening (openingRatio_mem hy) (openingRatio_mem hx)
    (strictAntiOn_openingRatio hx hy hxy)) zero_lt_two

theorem continuousOn_centerU : ContinuousOn centerU (Icc (0 : ℝ) 1) := by
  have h : ContinuousOn openingRatio (Icc (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx =>
      (add_pos_of_pos_of_nonneg zero_lt_one hx.1).ne'
  exact ((continuousOn_opening.comp h fun _ => openingRatio_mem).div_const 2).congr
    fun _ hx => centerU_eq hx

theorem centerU_image_Icc (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    centerU '' Icc a b = Icc (centerU b) (centerU a) := by
  have h := Icc_subset_Icc ha hb
  exact (continuousOn_centerU.mono h).image_Icc_of_antitoneOn hab
    (strictAntiOn_centerU.antitoneOn.mono h)

theorem deriv_openingB_two_mul_centerU_pos (hr : |r| < 1) :
    0 < deriv openingB (2 * centerU r) :=
  deriv_openingB_pos (Ioo_subset_Ioc_self (two_mul_centerU_mem_Ioo hr))

theorem hasDerivAt_centerU (hr : |r| < 1) :
    HasDerivAt centerU (-r / deriv openingB (2 * centerU r)) r := by
  have hw := two_mul_centerU_mem_Ioo hr
  have hc := cos_half_pos (Ioo_subset_Icc_self hw)
  have hi := hasDerivAt_invFunOn_Icc continuousOn_openingB strictMonoOn_openingB hw
    (hasDerivAt_openingB hw.1.ne' hc.ne').differentiableAt.hasDerivAt
    (deriv_openingB_two_mul_centerU_pos hr).ne'
  rw [openingB_two_mul_centerU hr.le] at hi
  have hl := (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
  refine ((hi.comp r hl).div_const 2).congr_deriv ?_
  norm_num
  ring

theorem deriv_centerU_zero : deriv centerU 0 = 0 := by
  simpa using (hasDerivAt_centerU (by simp : |(0 : ℝ)| < 1)).deriv

theorem hasDerivAt_deriv_centerU (hr : |r| < 1) :
    HasDerivAt (deriv centerU)
      (-(1 + 2 * deriv (deriv openingB) (2 * centerU r) * deriv centerU r ^ 2) /
        deriv openingB (2 * centerU r)) r := by
  have hw := two_mul_centerU_mem_Ioo hr
  have hc := cos_half_pos (Ioo_subset_Icc_self hw)
  have hu := (hasDerivAt_centerU hr).differentiableAt.hasDerivAt
  have hd := (hasDerivAt_deriv_openingB hw.1.ne' hc.ne').differentiableAt.hasDerivAt.comp r
    (hu.const_mul 2)
  have hp := deriv_openingB_two_mul_centerU_pos hr
  have h := (hasDerivAt_id' r).neg.fun_div hd hp.ne'
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact (isOpen_Ioo.eventually_mem (show r ∈ Ioo (-1 : ℝ) 1 from abs_lt.mp hr)).mono
      fun _ hx => (hasDerivAt_centerU (abs_lt.mpr hx)).deriv
  · simp only [Function.comp_apply, Pi.neg_apply, (hasDerivAt_centerU hr).deriv]
    field_simp
    ring

def centerJet (r u : ℝ) : ℝ × ℝ :=
  let (bp, bpp) := geomJet (2 * u) (1 - r * r)
  let up := -r / bp
  (up, -(1 + 2 * bpp * up * up) / bp)

theorem geomJet_centerU_eq (hr : |r| < 1) :
    geomJet (2 * centerU r) (1 - r * r) =
      (deriv openingB (2 * centerU r), deriv (deriv openingB) (2 * centerU r)) := by
  rw [← sq, ← openingB_two_mul_centerU hr.le]
  exact geomJet_eq (Ioo_subset_Ioc_self (two_mul_centerU_mem_Ioo hr))

theorem centerJet_eq (hr : |r| < 1) :
    centerJet r (centerU r) = (deriv centerU r, deriv (deriv centerU) r) := by
  rw [centerJet, geomJet_centerU_eq hr, (hasDerivAt_deriv_centerU hr).deriv,
    (hasDerivAt_centerU hr).deriv]
  simp only [sq, mul_assoc]

theorem center_slab (ha : 0 ≤ a) (hb : b < 1) (hr : r ∈ Icc a b) :
    centerU r ∈ Icc (centerU b) (centerU a) ∧
    0 < (geomJet (2 * centerU r) (1 - r * r)).1 ∧
    centerJet r (centerU r) = (deriv centerU r, deriv (deriv centerU) r) := by
  have h : |r| < 1 := (abs_of_nonneg (ha.trans hr.1)).trans_lt (hr.2.trans_lt hb)
  rw [← centerU_image_Icc (hr.1.trans hr.2) ha hb.le, geomJet_centerU_eq h]
  exact ⟨mem_image_of_mem centerU hr, deriv_openingB_two_mul_centerU_pos h, centerJet_eq h⟩

end DelaunayStretch.Calibration
