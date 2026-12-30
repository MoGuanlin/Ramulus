module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real Set

variable {w y : ℝ}

theorem cos_half_pos (hw : w ∈ Icc 0 (π / 2)) : 0 < cos (w / 2) := by
  apply cos_pos_of_mem_Ioo
  constructor <;> linarith [hw.1, hw.2, pi_pos]

theorem sinc_pos_on_opening (hw : w ∈ Icc 0 (π / 2)) : 0 < sinc w := by
  apply sinc_pos
  rw [abs_of_nonneg hw.1]
  linarith [hw.2, pi_pos]

theorem mul_cos_lt_sin (hw : w ∈ Ioc 0 (π / 2)) : w * cos w < sin w := by
  have hm : StrictMonoOn (fun x => sin x - x * cos x) (Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hd := (hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x))
    have hp := mul_pos hx.1 (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos]))
    rw [hd.deriv]
    linarith only [hp]
  simpa using hm (left_mem_Icc.mpr (by positivity)) (Ioc_subset_Icc_self hw) hw.1

theorem hasDerivAt_sinc (hw : w ≠ 0) :
    HasDerivAt sinc ((cos w - sinc w) / w) w := by
  have hd := (hasDerivAt_sin w).fun_div (hasDerivAt_id' w) hw
  refine (hd.congr_of_eventuallyEq ((eventually_ne_nhds hw).mono
    fun _ hx => sinc_of_ne_zero hx)).congr_deriv ?_
  rw [sinc_of_ne_zero hw]
  field_simp

theorem deriv_sinc_neg (hw : w ∈ Ioc 0 (π / 2)) : deriv sinc w < 0 := by
  rw [(hasDerivAt_sinc hw.1.ne').deriv, sinc_of_ne_zero hw.1.ne']
  exact div_neg_of_neg_of_pos (sub_neg.mpr ((lt_div_iff₀ hw.1).mpr
    (by rw [mul_comm]; exact mul_cos_lt_sin hw))) hw.1

theorem strictAntiOn_sinc : StrictAntiOn sinc (Icc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_sinc.continuousOn ?_
  rw [interior_Icc]
  exact fun _ h => deriv_sinc_neg ⟨h.1, h.2.le⟩

def openingB (w : ℝ) : ℝ := (1 - sinc w ^ 2) / cos (w / 2) ^ 2

theorem continuousOn_openingB : ContinuousOn openingB (Icc 0 (π / 2)) := by
  unfold openingB
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h =>
    pow_ne_zero _ (cos_half_pos h).ne'

theorem openingB_zero : openingB 0 = 0 := by simp [openingB]

theorem openingB_pi_div_two : openingB (π / 2) = 2 * (1 - 4 / π ^ 2) := by
  rw [openingB, sinc_of_ne_zero (by positivity), sin_pi_div_two, cos_sq,
    mul_div_cancel₀ _ two_ne_zero, cos_pi_div_two]
  ring

theorem one_lt_openingB_pi_div_two : 1 < openingB (π / 2) := by
  have h : 4 / π ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [pi_gt_three]
  rw [openingB_pi_div_two]
  linarith

theorem hasDerivAt_openingB (hw : w ≠ 0) (hc : cos (w / 2) ≠ 0) :
    HasDerivAt openingB (openingB w * tan (w / 2) -
      2 * (1 / cos (w / 2) ^ 2) * sinc w * deriv sinc w) w := by
  have hs := (hasDerivAt_sinc hw).differentiableAt.hasDerivAt
  have hd := ((hasDerivAt_id' w).div_const 2).cos
  refine (((hs.pow 2).const_sub 1).div (hd.pow 2) (pow_ne_zero _ hc)).congr_deriv ?_
  simp only [openingB, tan_eq_sin_div_cos, Pi.pow_apply]
  norm_num
  field_simp
  ring

theorem deriv_openingB_pos (hw : w ∈ Ioc 0 (π / 2)) : 0 < deriv openingB w := by
  have h := Ioc_subset_Icc_self hw
  have hc := cos_half_pos h
  have hs := sinc_pos_on_opening h
  have hb : 0 ≤ openingB w :=
    div_nonneg (sub_nonneg.mpr ((sq_le_one_iff₀ hs.le).mpr (sinc_le_one w))) (sq_nonneg _)
  have ht := tan_nonneg_of_nonneg_of_le_pi_div_two (half_pos hw.1).le
    (by linarith [hw.1, hw.2] : w / 2 ≤ π / 2)
  rw [(hasDerivAt_openingB hw.1.ne' hc.ne').deriv]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity) (deriv_sinc_neg hw)).trans_le
    (mul_nonneg hb ht))

theorem strictMonoOn_openingB : StrictMonoOn openingB (Icc 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuousOn_openingB ?_
  rw [interior_Icc]
  exact fun _ h => deriv_openingB_pos ⟨h.1, h.2.le⟩

theorem opening_equation_iff (hy : 0 ≤ y) (hw : w ∈ Icc 0 (π / 2)) :
    (1 + y) * sinc w = √(1 + y ^ 2 - 2 * y * cos w) ↔
      openingB w = 4 * y / (1 + y) ^ 2 := by
  have h : 0 < 1 + y := by positivity
  rw [eq_comm, sqrt_eq_iff_mul_self_eq_of_pos (mul_pos h (sinc_pos_on_opening hw)),
    openingB, div_eq_div_iff (pow_ne_zero _ (cos_half_pos hw).ne') (pow_ne_zero _ h.ne'),
    cos_sq, mul_div_cancel₀ _ two_ne_zero]
  constructor <;> intro he <;> linarith only [he]

def openingRatio (y : ℝ) : ℝ := (1 - y) / (1 + y)

theorem openingRatio_mem (hy : y ∈ Icc (0 : ℝ) 1) : openingRatio y ∈ Icc (0 : ℝ) 1 := by
  have h := add_pos_of_pos_of_nonneg zero_lt_one hy.1
  exact ⟨div_nonneg (sub_nonneg.mpr hy.2) h.le, (div_le_one h).mpr (by linarith [hy.1])⟩

theorem openingRatio_openingRatio (hy : y ∈ Icc (0 : ℝ) 1) :
    openingRatio (openingRatio y) = y := by
  have h := add_pos_of_pos_of_nonneg zero_lt_one (openingRatio_mem hy).1
  have hy' := add_pos_of_pos_of_nonneg zero_lt_one hy.1
  rw [openingRatio, div_eq_iff h.ne', openingRatio]
  field_simp
  ring

theorem strictAntiOn_openingRatio : StrictAntiOn openingRatio (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [openingRatio, openingRatio, div_lt_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]
  linarith only [hxy]

theorem opening_level_eq (hy : 0 ≤ y) : 4 * y / (1 + y) ^ 2 = 1 - openingRatio y ^ 2 := by
  unfold openingRatio
  field_simp
  ring

def opening (y : ℝ) : ℝ :=
  Function.invFunOn openingB (Icc 0 (π / 2)) (4 * y / (1 + y) ^ 2)

private theorem opening_level_mem_image (hy : y ∈ Icc (0 : ℝ) 1) :
    4 * y / (1 + y) ^ 2 ∈ openingB '' Icc 0 (π / 2) := by
  apply intermediate_value_Icc (by positivity) continuousOn_openingB
  rw [openingB_zero]
  refine ⟨div_nonneg (mul_nonneg (by norm_num) hy.1) (sq_nonneg _), ?_⟩
  rw [opening_level_eq hy.1]
  exact (sub_le_self _ (sq_nonneg _)).trans one_lt_openingB_pi_div_two.le

theorem opening_mem (hy : y ∈ Icc (0 : ℝ) 1) : opening y ∈ Icc 0 (π / 2) :=
  Function.invFunOn_mem (opening_level_mem_image hy)

theorem openingB_opening (hy : y ∈ Icc (0 : ℝ) 1) :
    openingB (opening y) = 4 * y / (1 + y) ^ 2 :=
  Function.invFunOn_eq (opening_level_mem_image hy)

theorem openingB_opening_ratio {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    openingB (opening (openingRatio r)) = 1 - r ^ 2 := by
  rw [openingB_opening (openingRatio_mem hr), opening_level_eq (openingRatio_mem hr).1,
    openingRatio_openingRatio hr]

theorem opening_eq_iff (hy : y ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc 0 (π / 2)) :
    opening y = w ↔ (1 + y) * sinc w = √(1 + y ^ 2 - 2 * y * cos w) := by
  rw [opening_equation_iff hy.1 hw, ← openingB_opening hy,
    strictMonoOn_openingB.injOn.eq_iff hw (opening_mem hy), eq_comm]

theorem strictMonoOn_opening : StrictMonoOn opening (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  apply (strictMonoOn_openingB.lt_iff_lt (opening_mem hx) (opening_mem hy)).mp
  rw [openingB_opening hx, openingB_opening hy, opening_level_eq hx.1, opening_level_eq hy.1]
  exact sub_lt_sub_left ((sq_lt_sq₀ (openingRatio_mem hy).1 (openingRatio_mem hx).1).mpr
    (strictAntiOn_openingRatio hx hy hxy)) _

theorem continuousOn_opening : ContinuousOn opening (Icc (0 : ℝ) 1) := by
  have he := continuousOn_openingB.domRestrict.isClosedEmbedding
    strictMonoOn_openingB.injOn.injective
  let g : Icc (0 : ℝ) 1 → Icc 0 (π / 2) := fun y => ⟨opening y, opening_mem y.property⟩
  have hg : Continuous g := by
    apply he.isEmbedding.continuous_iff.mpr
    change Continuous (fun y : Icc (0 : ℝ) 1 => openingB (opening y))
    simp_rw [fun y : Icc (0 : ℝ) 1 => openingB_opening y.property]
    refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
    exact pow_ne_zero _ (add_pos_of_pos_of_nonneg zero_lt_one y.property.1).ne'
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hg)

theorem opening_zero : opening 0 = 0 := by
  rw [opening_eq_iff (by simp) (left_mem_Icc.mpr (by positivity))]
  simp

theorem opening_pos (hy : y ∈ Ioc (0 : ℝ) 1) : 0 < opening y := by
  simpa only [opening_zero] using
    strictMonoOn_opening (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self hy) hy.1

theorem opening_lt_pi_div_two (hy : y ∈ Icc (0 : ℝ) 1) : opening y < π / 2 := by
  apply (strictMonoOn_openingB.lt_iff_lt (opening_mem hy) (right_mem_Icc.mpr (by positivity))).mp
  rw [openingB_opening hy, opening_level_eq hy.1]
  exact (sub_le_self _ (sq_nonneg _)).trans_lt one_lt_openingB_pi_div_two

theorem openingB_two_mul_of_cos_eq {D : ℝ} (hc : cos D = D) : openingB (2 * D) = 1 := by
  have hD : D ≠ 0 := by rintro rfl; simp at hc
  have hs : sinc (2 * D) = sin D := by
    rw [sinc_of_ne_zero (mul_ne_zero two_ne_zero hD), sin_two_mul, hc]
    field_simp
  rw [openingB, hs, mul_div_cancel_left₀ _ two_ne_zero, ← cos_sq', hc, div_self (pow_ne_zero _ hD)]

theorem opening_one_of_cos_eq {D : ℝ} (hD : 2 * D ∈ Icc 0 (π / 2)) (hc : cos D = D) :
    opening 1 = 2 * D := by
  have h : (1 : ℝ) ∈ Icc 0 1 := by simp
  apply strictMonoOn_openingB.injOn (opening_mem h) hD
  rw [openingB_opening h, openingB_two_mul_of_cos_eq hc]
  norm_num

end DelaunayStretch.Calibration
