module

public import DelaunayStretch.Criticality.OppositeNonnegativeTilt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Wedge
open Real Set

variable {w : ℝ}

def tiltLambda : ℝ := arccos (100 / 159)

def tiltV₀ (w : ℝ) : ℝ := 2 * arctan w - tiltLambda

theorem cos_tiltLambda : cos tiltLambda = 100 / 159 :=
  cos_arccos (by norm_num) (by norm_num)

theorem cos_tiltLambda_lt : cos tiltLambda < 63 / 100 := by
  rw [cos_tiltLambda]
  norm_num

theorem sin_tiltLambda_mem : sin tiltLambda ∈ Ioo (77 / 100) (78 / 100) := by
  rw [tiltLambda, sin_arccos]
  exact ⟨lt_sqrt_of_sq_lt (by norm_num), (sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private theorem five_thirds_lt_sqrt_three : (5 : ℝ) / 3 < √3 :=
  lt_sqrt_of_sq_lt (by norm_num)

theorem tiltLambda_mem : tiltLambda ∈ Ioo (π / 6) (π / 2) := by
  refine ⟨?_, arccos_lt_pi_div_two.mpr (by norm_num)⟩
  have h : 100 / 159 < cos (π / 6) := by
    rw [cos_pi_div_six]
    linarith only [five_thirds_lt_sqrt_three]
  have hl := arccos_lt_arccos (by norm_num) h (cos_le_one _)
  rwa [arccos_cos (by positivity) (by linarith only [pi_pos])] at hl

theorem tiltV₀_lt_pi_div_two (hw : w ≤ π / 2) : tiltV₀ w < π / 2 := by
  have ht : w < tan (π / 3) := by
    rw [tan_pi_div_three]
    exact lt_trans (by linarith only [hw, pi_lt_d2]) five_thirds_lt_sqrt_three
  have ha := arctan_strictMono ht
  rw [arctan_tan (by linarith only [pi_pos]) (by linarith only [pi_pos])] at ha
  rw [tiltV₀]
  linarith only [ha, tiltLambda_mem.1]

theorem sin_tiltV₀ (w : ℝ) :
    sin (tiltV₀ w) = (2 * w * cos tiltLambda + (w ^ 2 - 1) * sin tiltLambda) / (1 + w ^ 2) := by
  have hc : cos (2 * arctan w) ≠ -1 := by
    rw [cos_two_mul]
    linarith only [sq_pos_of_pos (cos_arctan_pos w)]
  rw [tiltV₀, sin_sub, sin_eq_two_mul_tan_half_div_one_add_tan_half_sq (2 * arctan w),
    cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq _ hc, mul_div_cancel_left₀ _ two_ne_zero,
    tan_arctan]
  ring

def tiltPoly (w : ℝ) : ℝ :=
  77 / 100 - 63 / 50 * w + 3 / 100 * w ^ 2 + 2 / 3 * w ^ 4 - 2 / 15 * w ^ 6

theorem hasDerivAt_tiltPoly (w : ℝ) :
    HasDerivAt tiltPoly (-(63 / 50) + 3 / 50 * w + 8 / 3 * w ^ 3 - 4 / 5 * w ^ 5) w := by
  have h := hasDerivAt_id' w
  have h₁ := (h.const_mul (63 / 50)).const_sub (77 / 100)
  have h₂ := h₁.fun_add ((h.fun_pow 2).const_mul (3 / 100))
  have h₃ := h₂.fun_add ((h.fun_pow 4).const_mul (2 / 3))
  exact (h₃.fun_sub ((h.fun_pow 6).const_mul (2 / 15))).congr_deriv (by ring)

theorem hasDerivAt_deriv_tiltPoly (w : ℝ) :
    HasDerivAt (deriv tiltPoly) (3 / 50 + 8 * w ^ 2 - 4 * w ^ 4) w := by
  rw [show deriv tiltPoly = _ from funext fun x => (hasDerivAt_tiltPoly x).deriv]
  have h := hasDerivAt_id' w
  have h₁ := (h.const_mul (3 / 50)).const_add (-(63 / 50))
  have h₂ := h₁.fun_add ((h.fun_pow 3).const_mul (8 / 3))
  exact (h₂.fun_sub ((h.fun_pow 5).const_mul (4 / 5))).congr_deriv (by ring)

theorem strictConvexOn_tiltPoly : StrictConvexOn ℝ (Icc 0 1) tiltPoly := by
  refine strictConvexOn_of_deriv2_pos' (convex_Icc _ _) (by unfold tiltPoly; fun_prop) ?_
  intro w hw
  change 0 < deriv (deriv tiltPoly) w
  rw [(hasDerivAt_deriv_tiltPoly w).deriv]
  have h : w ^ 2 ≤ 1 := pow_le_one₀ hw.1 hw.2
  linarith only [sq_nonneg w, mul_le_mul_of_nonneg_left h (sq_nonneg w)]

theorem tiltPoly_tangent (hw : w ∈ Icc 0 1) :
    13867 / 1749600 + 569 / 48600 * w ≤ tiltPoly w := by
  have hc := strictConvexOn_tiltPoly.convexOn
  have hm : (5 / 6 : ℝ) ∈ Icc 0 1 := by norm_num
  have hd := hasDerivAt_tiltPoly (5 / 6)
  have hp : tiltPoly (5 / 6) = 30937 / 1749600 := by norm_num [tiltPoly]
  rcases lt_trichotomy (5 / 6) w with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt hm hw h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), hp] at hs
    linarith only [hs]
  · norm_num [hp]
  · have hs := hc.slope_le_of_hasDerivAt hw hm h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h), hp] at hs
    linarith only [hs]

theorem tiltPoly_pos (hw : w ∈ Icc 0 1) : 0 < tiltPoly w :=
  lt_of_lt_of_le (add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by norm_num) hw.1)) (tiltPoly_tangent hw)

theorem tiltPoly_le_gap (hw : w ∈ Icc 0 1) :
    tiltPoly w ≤ (4 / 5 * w * sin w - sin (tiltV₀ w)) * (1 + w ^ 2) := by
  have hd : 0 < 1 + w ^ 2 := by positivity
  have hs := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hw.1) (mul_nonneg hw.1 hd.le)
  have hc := mul_le_mul_of_nonneg_left cos_tiltLambda_lt.le hw.1
  have hl := mul_le_mul_of_nonpos_left sin_tiltLambda_mem.1.le
    (sub_nonpos.mpr (pow_le_one₀ hw.1 hw.2 : w ^ 2 ≤ 1))
  rw [tiltPoly, sub_mul, sin_tiltV₀, div_mul_cancel₀ _ hd.ne']
  linarith only [hs, hc, hl]

theorem sin_tiltV₀_lt_of_le_one (hw : w ∈ Icc 0 1) :
    sin (tiltV₀ w) < 4 / 5 * w * sin w := by
  have h := (tiltPoly_pos hw).trans_le (tiltPoly_le_gap hw)
  exact sub_pos.mp (pos_of_mul_pos_left h (by positivity))

def tiltQ (w : ℝ) : ℝ :=
  (126 / 100 * w + 78 / 100 * (w ^ 2 - 1)) / (1 + w ^ 2)

theorem sin_tiltV₀_le_tiltQ (hw : 1 ≤ w) : sin (tiltV₀ w) ≤ tiltQ w := by
  rw [sin_tiltV₀, tiltQ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hc := mul_le_mul_of_nonneg_left cos_tiltLambda_lt.le (zero_le_one.trans hw)
  have hs := mul_le_mul_of_nonneg_left sin_tiltLambda_mem.2.le
    (sub_nonneg.mpr (one_le_pow₀ hw : 1 ≤ w ^ 2))
  linarith only [hc, hs]

theorem tiltQ_one : tiltQ 1 = 63 / 100 := by
  norm_num [tiltQ]

theorem hasDerivAt_tiltQ (w : ℝ) :
    HasDerivAt tiltQ ((126 / 100 * (1 - w ^ 2) + 78 / 100 * (4 * w)) / (1 + w ^ 2) ^ 2) w := by
  have h := hasDerivAt_id' w
  have hn := (h.const_mul (126 / 100)).fun_add
    (((h.fun_pow 2).sub_const 1).const_mul (78 / 100))
  exact (hn.fun_div ((h.fun_pow 2).const_add 1) (by positivity)).congr_deriv (by ring)

theorem deriv_tiltQ_le (hw : 1 ≤ w) : deriv tiltQ w ≤ 78 / 100 := by
  rw [(hasDerivAt_tiltQ w).deriv, div_le_iff₀ (by positivity)]
  have h : 4 * w ≤ (1 + w ^ 2) ^ 2 := by
    linarith only [sq_nonneg (w ^ 2 - 1), mul_nonneg (zero_le_one.trans hw) (sub_nonneg.mpr hw)]
  linarith only [h, one_le_pow₀ hw (n := 2)]

theorem one_le_sin_add_mul_cos (hw : w ∈ Icc 1 (π / 2)) :
    1 ≤ sin w + w * cos w := by
  have hw₀ := zero_le_one.trans hw.1
  have hs := sin_nonneg_of_nonneg_of_le_pi hw₀ (hw.2.trans (half_lt_self pi_pos).le)
  have hc := cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hw₀, hw.2⟩
  linarith only [sin_sq_add_cos_sq w, mul_le_of_le_one_right hs (sin_le_one w),
    mul_le_of_le_one_right hc (cos_le_one w), le_mul_of_one_le_left hc hw.1]

private theorem hasDerivAt_tiltGap (w : ℝ) :
    HasDerivAt (fun x => 4 / 5 * x * sin x - tiltQ x)
      (4 / 5 * (sin w + w * cos w) - deriv tiltQ w) w := by
  have h := ((hasDerivAt_id' w).const_mul (4 / 5)).fun_mul (hasDerivAt_sin w)
  exact (h.fun_sub (hasDerivAt_tiltQ w).differentiableAt.hasDerivAt).congr_deriv (by ring)

theorem strictMonoOn_tiltGap :
    StrictMonoOn (fun w => 4 / 5 * w * sin w - tiltQ w) (Icc 1 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun w _ => (hasDerivAt_tiltGap w).continuousAt.continuousWithinAt) ?_
  intro w hw
  have hm : w ∈ Icc 1 (π / 2) := interior_subset hw
  rw [(hasDerivAt_tiltGap w).deriv]
  linarith only [one_le_sin_add_mul_cos hm, deriv_tiltQ_le hm.1]

theorem tiltQ_lt (hw : w ∈ Icc 1 (π / 2)) : tiltQ w < 4 / 5 * w * sin w := by
  have h₁ : (1 : ℝ) ∈ Icc 1 (π / 2) := left_mem_Icc.mpr (hw.1.trans hw.2)
  have h := strictMonoOn_tiltGap.monotoneOn h₁ hw hw.1
  rw [tiltQ_one] at h
  linarith only [h, sin_ge_sub_cube zero_le_one]

theorem sin_tiltV₀_lt (hw : w ∈ Icc 0 (π / 2)) :
    sin (tiltV₀ w) < 4 / 5 * w * sin w := by
  rcases le_total w 1 with h | h
  · exact sin_tiltV₀_lt_of_le_one ⟨hw.1, h⟩
  · exact (sin_tiltV₀_le_tiltQ h).trans_lt (tiltQ_lt ⟨h, hw.2⟩)

theorem tilt_sine_bounds (hw : w ∈ Ioo 0 (π / 2)) :
    tiltV₀ w < π / 2 ∧ sin (tiltV₀ w) < 4 / 5 * w * sin w :=
  ⟨tiltV₀_lt_pi_div_two hw.2.le, sin_tiltV₀_lt (Ioo_subset_Icc_self hw)⟩

end DelaunayStretch.Wedge
