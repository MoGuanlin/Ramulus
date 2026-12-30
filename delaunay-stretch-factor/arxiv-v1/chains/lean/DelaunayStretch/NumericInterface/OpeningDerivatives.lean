module

public import DelaunayStretch.NumericInterface.Opening
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real Set
open scoped Topology

variable {w y : ℝ}

theorem hasDerivAt_deriv_sinc (hw : w ≠ 0) :
    HasDerivAt (deriv sinc) (-sinc w - 2 * deriv sinc w / w) w := by
  have hs := (hasDerivAt_sinc hw).differentiableAt.hasDerivAt
  have hd := ((hasDerivAt_cos w).fun_sub hs).fun_div (hasDerivAt_id' w) hw
  refine (hd.congr_of_eventuallyEq ((eventually_ne_nhds hw).mono
    fun _ hx => (hasDerivAt_sinc hx).deriv)).congr_deriv ?_
  rw [(hasDerivAt_sinc hw).deriv, sinc_of_ne_zero hw]
  field_simp
  ring

private theorem hasDerivAt_secSq_half (hc : cos (w / 2) ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / cos (x / 2) ^ 2)
      (1 / cos (w / 2) ^ 2 * tan (w / 2)) w := by
  have hd := ((hasDerivAt_id' w).div_const 2).cos
  refine ((hasDerivAt_const w (1 : ℝ)).fun_div (hd.fun_pow 2)
    (pow_ne_zero _ hc)).congr_deriv ?_
  rw [tan_eq_sin_div_cos]
  norm_num
  field_simp

theorem hasDerivAt_deriv_openingB (hw : w ≠ 0) (hc : cos (w / 2) ≠ 0) :
    HasDerivAt (deriv openingB)
      (2 * deriv openingB w * tan (w / 2) +
        openingB w * (1 / cos (w / 2) ^ 2 / 2 - tan (w / 2) ^ 2) -
        2 * (1 / cos (w / 2) ^ 2) * (deriv sinc w ^ 2 + sinc w * deriv (deriv sinc) w)) w := by
  have hb := (hasDerivAt_openingB hw hc).differentiableAt.hasDerivAt
  have hj := (hasDerivAt_tan hc).comp w ((hasDerivAt_id' w).div_const 2)
  have ha := hasDerivAt_secSq_half hc
  have hs := (hasDerivAt_sinc hw).differentiableAt.hasDerivAt
  have hsp := (hasDerivAt_deriv_sinc hw).differentiableAt.hasDerivAt
  have hd := (hb.fun_mul hj).fun_sub (((ha.const_mul 2).fun_mul hs).fun_mul hsp)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hcos : ContinuousAt (fun x : ℝ => cos (x / 2)) w := by fun_prop
    exact ((eventually_ne_nhds hw).and (hcos.eventually_ne hc)).mono
      fun _ hx => (hasDerivAt_openingB hx.1 hx.2).deriv
  · simp only [Function.comp_apply, (hasDerivAt_openingB hw hc).deriv]
    ring

def geomJet (w b : ℝ) : ℝ × ℝ :=
  let si := sin w / w
  let sp := (cos w - si) / w
  let spp := -si - 2 * sp / w
  let a := 1 / cos (w / 2) ^ 2
  let t := tan (w / 2)
  let bp := b * t - 2 * a * si * sp
  (bp, 2 * bp * t + b * (a / 2 - t * t) - 2 * a * (sp * sp + si * spp))

theorem geomJet_eq (hw : w ∈ Ioc 0 (π / 2)) :
    geomJet w (openingB w) = (deriv openingB w, deriv (deriv openingB) w) := by
  have hc := (cos_half_pos (Ioc_subset_Icc_self hw)).ne'
  rw [(hasDerivAt_deriv_openingB hw.1.ne' hc).deriv, (hasDerivAt_openingB hw.1.ne' hc).deriv,
    (hasDerivAt_deriv_sinc hw.1.ne').deriv, (hasDerivAt_sinc hw.1.ne').deriv,
    sinc_of_ne_zero hw.1.ne']
  simp only [geomJet, sq]

def openingR (w : ℝ) : ℝ := √(1 - openingB w)

def openingY (w : ℝ) : ℝ := openingRatio (openingR w)

theorem opening_image_Icc : opening '' Icc (0 : ℝ) 1 = Icc 0 (opening 1) := by
  rw [continuousOn_opening.image_Icc_of_monotoneOn zero_le_one strictMonoOn_opening.monotoneOn,
    opening_zero]

theorem opening_image_Ioo : opening '' Ioo (0 : ℝ) 1 = Ioo 0 (opening 1) := by
  rw [continuousOn_opening.image_Ioo_of_strictMonoOn zero_le_one strictMonoOn_opening,
    opening_zero]

theorem opening_mem_Ioo (hy : y ∈ Ioo (0 : ℝ) 1) : opening y ∈ Ioo 0 (opening 1) :=
  opening_image_Ioo ▸ mem_image_of_mem opening hy

private theorem outward_angle_mem (hw : w ∈ Ioo 0 (opening 1)) : w ∈ Ioc 0 (π / 2) :=
  ⟨hw.1, (hw.2.trans (opening_lt_pi_div_two (by simp))).le⟩

theorem openingB_mem_Ioo (hw : w ∈ Ioo 0 (opening 1)) : openingB w ∈ Ioo (0 : ℝ) 1 := by
  have h := Ioc_subset_Icc_self (outward_angle_mem hw)
  have h1 : openingB (opening 1) = 1 := by rw [openingB_opening (by simp)]; norm_num
  rw [mem_Ioo, ← openingB_zero, ← h1]
  exact ⟨strictMonoOn_openingB (left_mem_Icc.mpr (by positivity)) h hw.1,
    strictMonoOn_openingB h (opening_mem (by simp)) hw.2⟩

theorem openingR_opening (hy : y ∈ Icc (0 : ℝ) 1) : openingR (opening y) = openingRatio y := by
  rw [openingR, openingB_opening hy, opening_level_eq hy.1, sub_sub_cancel,
    sqrt_sq (openingRatio_mem hy).1]

theorem openingY_opening (hy : y ∈ Icc (0 : ℝ) 1) : openingY (opening y) = y := by
  rw [openingY, openingR_opening hy, openingRatio_openingRatio hy]

theorem opening_openingY (hw : w ∈ Icc 0 (opening 1)) : opening (openingY w) = w := by
  rw [← opening_image_Icc] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  rw [openingY_opening hy]

theorem openingR_mem (hw : w ∈ Icc 0 (opening 1)) : openingR w ∈ Icc (0 : ℝ) 1 := by
  rw [← opening_image_Icc] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  rw [openingR_opening hy]
  exact openingRatio_mem hy

theorem openingR_mem_Ioo (hw : w ∈ Ioo 0 (opening 1)) : openingR w ∈ Ioo (0 : ℝ) 1 := by
  have hb := openingB_mem_Ioo hw
  have hr := sub_pos.mpr hb.2
  exact ⟨sqrt_pos.mpr hr, (sqrt_lt_sqrt hr.le (sub_lt_self 1 hb.1)).trans_eq sqrt_one⟩

theorem openingY_mem_Ioo (hw : w ∈ Ioo 0 (opening 1)) : openingY w ∈ Ioo (0 : ℝ) 1 := by
  rw [← opening_image_Ioo] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  rwa [openingY_opening (Ioo_subset_Icc_self hy)]

theorem strictAntiOn_openingR : StrictAntiOn openingR (Icc 0 (opening 1)) := by
  rw [← opening_image_Icc]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [openingR_opening hx, openingR_opening hy]
  exact strictAntiOn_openingRatio hx hy ((strictMonoOn_opening.lt_iff_lt hx hy).mp hxy)

theorem strictMonoOn_openingY : StrictMonoOn openingY (Icc 0 (opening 1)) :=
  strictAntiOn_openingRatio.comp strictAntiOn_openingR fun _ => openingR_mem

theorem continuousOn_openingR : ContinuousOn openingR (Icc 0 (opening 1)) :=
  (continuousOn_const.sub (continuousOn_openingB.mono
    (Icc_subset_Icc le_rfl (opening_lt_pi_div_two (by simp)).le))).sqrt

theorem continuousOn_openingY : ContinuousOn openingY (Icc 0 (opening 1)) :=
  (continuousOn_const.sub continuousOn_openingR).div
    (continuousOn_const.add continuousOn_openingR) fun _ hw =>
      (add_pos_of_pos_of_nonneg zero_lt_one (openingR_mem hw).1).ne'

theorem openingY_image_Icc {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ opening 1) :
    openingY '' Icc a b = Icc (openingY a) (openingY b) := by
  have h := Icc_subset_Icc ha hb
  exact (continuousOn_openingY.mono h).image_Icc_of_monotoneOn hab
    (strictMonoOn_openingY.monotoneOn.mono h)

theorem hasDerivAt_openingRatio (hy : 1 + y ≠ 0) :
    HasDerivAt openingRatio (-2 / (1 + y) ^ 2) y := by
  have hd := hasDerivAt_id' y
  refine ((hd.const_sub 1).fun_div (hd.const_add 1) hy).congr_deriv ?_
  ring

theorem hasDerivAt_openingR (hw : w ∈ Ioo 0 (opening 1)) :
    HasDerivAt openingR (-deriv openingB w / (2 * openingR w)) w := by
  have hc := cos_half_pos (Ioc_subset_Icc_self (outward_angle_mem hw))
  have hb := (hasDerivAt_openingB hw.1.ne' hc.ne').differentiableAt.hasDerivAt
  exact (hb.const_sub 1).sqrt (sub_pos.mpr (openingB_mem_Ioo hw).2).ne'

theorem hasDerivAt_openingY (hw : w ∈ Ioo 0 (opening 1)) :
    HasDerivAt openingY (deriv openingB w / (openingR w * (1 + openingR w) ^ 2)) w := by
  have hr := (openingR_mem_Ioo hw).1
  have hd := hasDerivAt_openingRatio (add_pos zero_lt_one hr).ne'
  refine (hd.comp w (hasDerivAt_openingR hw)).congr_deriv ?_
  field_simp

theorem deriv_openingY_pos (hw : w ∈ Ioo 0 (opening 1)) : 0 < deriv openingY w := by
  rw [(hasDerivAt_openingY hw).deriv]
  have hr := (openingR_mem_Ioo hw).1
  exact div_pos (deriv_openingB_pos (outward_angle_mem hw)) (by positivity)

theorem hasDerivAt_deriv_openingY (hw : w ∈ Ioo 0 (opening 1)) :
    HasDerivAt (deriv openingY)
      (deriv openingY w * (deriv (deriv openingB) w / deriv openingB w +
        deriv openingB w / (2 * openingR w) * (1 / openingR w + 2 / (1 + openingR w)))) w := by
  have hc := cos_half_pos (Ioc_subset_Icc_self (outward_angle_mem hw))
  have hbp := (hasDerivAt_deriv_openingB hw.1.ne' hc.ne').differentiableAt.hasDerivAt
  have hr := hasDerivAt_openingR hw
  have hr₀ := (openingR_mem_Ioo hw).1
  have hd := hbp.fun_div (hr.fun_mul ((hr.const_add 1).fun_pow 2)) (by positivity)
  refine (hd.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hw).mono
    fun _ hx => (hasDerivAt_openingY hx).deriv)).congr_deriv ?_
  have hb₀ := deriv_openingB_pos (outward_angle_mem hw)
  rw [(hasDerivAt_openingY hw).deriv]
  norm_num
  field_simp
  ring

def outwardJet (w : ℝ) : ℝ × ℝ :=
  let r := openingR w
  let (bp, bpp) := geomJet w (openingB w)
  let yp := bp / r / (1 + r) / (1 + r)
  (yp, yp * (bpp / bp + bp / (2 * r) * (1 / r + 2 / (1 + r))))

theorem outwardJet_eq (hw : w ∈ Ioo 0 (opening 1)) :
    outwardJet w = (deriv openingY w, deriv (deriv openingY) w) := by
  rw [outwardJet, geomJet_eq (outward_angle_mem hw), (hasDerivAt_deriv_openingY hw).deriv,
    (hasDerivAt_openingY hw).deriv]
  simp only [div_mul_eq_div_div, sq]

theorem hasDerivAt_opening (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt opening (deriv openingY (opening y))⁻¹ y := by
  have hw := opening_mem_Ioo hy
  have hn := Icc_mem_nhds hy.1 hy.2
  exact HasDerivAt.of_local_left_inverse (continuousOn_opening.continuousAt hn)
    (hasDerivAt_openingY hw).differentiableAt.hasDerivAt (deriv_openingY_pos hw).ne'
    (Filter.eventually_of_mem hn fun _ hx => openingY_opening hx)

theorem deriv_opening_pos (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < deriv opening y := by
  rw [(hasDerivAt_opening hy).deriv]
  exact inv_pos.mpr (deriv_openingY_pos (opening_mem_Ioo hy))

theorem hasDerivAt_deriv_opening (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv opening)
      (-deriv (deriv openingY) (opening y) / deriv openingY (opening y) ^ 3) y := by
  have hw := opening_mem_Ioo hy
  have hd := (hasDerivAt_deriv_openingY hw).differentiableAt.hasDerivAt.comp y
    (hasDerivAt_opening hy)
  have hi := hd.inv (deriv_openingY_pos hw).ne'
  refine (hi.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hy).mono
    fun _ hx => (hasDerivAt_opening hx).deriv)).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem opening_jet (hw : w ∈ Ioo 0 (opening 1)) :
    deriv opening (openingY w) = 1 / (outwardJet w).1 ∧
    deriv (deriv opening) (openingY w) = -(outwardJet w).2 * (1 / (outwardJet w).1) ^ 3 := by
  have hy := openingY_mem_Ioo hw
  rw [(hasDerivAt_deriv_opening hy).deriv, (hasDerivAt_opening hy).deriv,
    opening_openingY (Ioo_subset_Icc_self hw), outwardJet_eq hw]
  simp only [div_eq_mul_inv, one_mul, inv_pow, and_self]

end DelaunayStretch.Calibration
