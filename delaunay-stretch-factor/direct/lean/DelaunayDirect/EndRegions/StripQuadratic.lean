import DelaunayDirect.EndRegions.StripHessian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Function Real Set

variable {a c η x s y t Bg : ℝ} {U : ℝ → ℝ}

lemma stripCenter_mem : stripCenter ∈ stripBox := Metric.mem_closedBall_self (by norm_num)

lemma stripBox_line (hp : (x, s) ∈ stripBox) (hq : (y, t) ∈ stripBox)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    (x + r * (y - x), s + r * (t - s)) ∈ stripBox :=
  (convex_closedBall stripCenter 0.008).add_smul_sub_mem hp hq hr

private lemma line_quadratic {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f r)
    (hf' : DifferentiableOn ℝ (deriv f) (Icc 0 1))
    (hK : ∀ r ∈ Icc (0 : ℝ) 1, K ≤ deriv (deriv f) r) :
    f 0 + deriv f 0 + K / 2 ≤ f 1 := by
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hl (r : ℝ) (hr : r ∈ Icc 0 1) : deriv f 0 + K * r ≤ deriv f r := by
    have h := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hf'.continuousOn
      (hf'.mono interior_subset) (fun z hz => hK z (interior_subset hz))
      0 (left_mem_Icc.mpr hle) r hr hr.1
    linarith
  have hi := hf'.continuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hle
  have hc : Continuous (fun r : ℝ => K * r) := continuous_const.mul continuous_id
  have h := intervalIntegral.integral_mono_on (f := fun r => deriv f 0 + K * r) hle
    ((continuous_const.add hc).intervalIntegrable _ _) hi hl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => (hf z (by rwa [uIcc_of_le hle] at hz)).hasDerivAt) hi,
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_id] at h
  linarith

variable (ha : IsCosineRoot a)
  (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
  (hU' : DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)))
  (hm : ∀ x s, (x, s) ∈ stripBox → stripMinorTest η c U x s)

section Tangent

include ha hU hU' hm

theorem stripGap_quadratic (hp : (x, s) ∈ stripBox) (hq : (y, t) ∈ stripBox) :
    stripGap a c U x s + (stripJx c U x s * (y - x) + stripJs c U x s * (t - s)) +
      η / 2 * ((y - x) ^ 2 + (t - s) ^ 2) ≤ stripGap a c U y t := by
  have core (r : ℝ) (hr : r ∈ Icc 0 1) := stripBox_core ha (stripBox_line hp hq hr)
  have h := line_quadratic
    (fun r hr => (stripLine_hasDerivAt c hU (core r hr)).differentiableAt)
    (fun r hr => (stripLine_deriv_hasDerivAt c hU hU' (core r hr)).differentiableAt
      |>.differentiableWithinAt)
    (fun r hr => stripLine_second_ge hU hU' (core r hr) (hm _ _ (stripBox_line hp hq hr)))
  rw [(stripLine_hasDerivAt c hU (core 0 (left_mem_Icc.mpr zero_le_one))).deriv] at h
  simpa only [stripLine, zero_mul, add_zero, one_mul, add_sub_cancel, div_mul_eq_mul_div]
    using h

theorem stripGap_stationary_lower (hp : (x, s) ∈ stripBox)
    (hx : HasDerivAt (fun z => stripGap a c U z s) 0 x)
    (hs : HasDerivAt (stripGap a c U x) 0 s) (hq : (y, t) ∈ stripBox) :
    stripGap a c U x s + η / 2 * ((y - x) ^ 2 + (t - s) ^ 2) ≤ stripGap a c U y t := by
  have h := stripBox_core ha hp
  simpa only [(stripGap_hasDerivAt_x c hU h).unique hx, (stripGap_hasDerivAt_s c hU h).unique hs,
    zero_mul, add_zero] using stripGap_quadratic ha hU hU' hm hp hq

theorem stripGap_unique_min_of_stationary (hη : 0 < η) (hp : (x, s) ∈ stripBox)
    (hx : HasDerivAt (fun z => stripGap a c U z s) 0 x)
    (hs : HasDerivAt (stripGap a c U x) 0 s) :
    IsMinOn (uncurry (stripGap a c U)) stripBox (x, s) ∧
    ∀ q ∈ stripBox, IsMinOn (uncurry (stripGap a c U)) stripBox q → q = (x, s) := by
  have lower {y t : ℝ} (hq : (y, t) ∈ stripBox) :=
    stripGap_stationary_lower ha hU hU' hm hp hx hs hq
  constructor
  · rw [isMinOn_iff]
    rintro ⟨y, t⟩ hq
    refine le_trans ?_ (lower hq)
    exact le_add_of_nonneg_right (by positivity)
  · rintro ⟨y, t⟩ hq hmin
    have he := (lower hq).trans (isMinOn_iff.mp hmin _ hp)
    have hz : (y - x) ^ 2 + (t - s) ^ 2 = 0 := by
      apply le_antisymm _ (by positivity)
      exact nonpos_of_mul_nonpos_right ((add_le_iff_nonpos_right _).mp he) (half_pos hη)
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff, sub_eq_zero, sub_eq_zero] at hz
    exact Prod.ext hz.1 hz.2

end Tangent

def stripCenterGradSq (c : ℝ) (U : ℝ → ℝ) :=
  stripJx c U stripCenter.1 stripCenter.2 ^ 2 + stripJs c U stripCenter.1 stripCenter.2 ^ 2

def stripCenterDist (x s : ℝ) := √((x - stripCenter.1) ^ 2 + (s - stripCenter.2) ^ 2)

lemma stripCenterDist_sq (x s : ℝ) :
    stripCenterDist x s ^ 2 = (x - stripCenter.1) ^ 2 + (s - stripCenter.2) ^ 2 :=
  sq_sqrt (by positivity)

private lemma neg_sqrt_mul_le_dot {A B : ℝ} (hg : A ^ 2 + B ^ 2 ≤ Bg) (u v : ℝ) :
    -(√Bg * √(u ^ 2 + v ^ 2)) ≤ A * u + B * v := by
  have hB := (show 0 ≤ A ^ 2 + B ^ 2 by positivity).trans hg
  rw [neg_le, ← sqrt_mul hB]
  apply le_sqrt_of_sq_le
  linarith only [sq_nonneg (A * v - B * u),
    mul_le_mul_of_nonneg_right hg (show 0 ≤ u ^ 2 + v ^ 2 by positivity)]

variable (hg : stripCenterGradSq c U ≤ Bg)

include ha hU hU' hm hg

theorem stripGap_center_lower (hp : (x, s) ∈ stripBox) :
    stripGap a c U stripCenter.1 stripCenter.2 - √Bg * stripCenterDist x s +
      η / 2 * stripCenterDist x s ^ 2 ≤ stripGap a c U x s := by
  rw [stripCenterDist_sq, sub_eq_add_neg]
  refine le_trans ?_ (stripGap_quadratic ha hU hU' hm stripCenter_mem hp)
  exact add_le_add_left (add_le_add_right (neg_sqrt_mul_le_dot hg _ _) _) _

theorem stripGap_center_loss (hη : 0 < η) (hp : (x, s) ∈ stripBox) :
    stripGap a c U stripCenter.1 stripCenter.2 - Bg / (2 * η) ≤ stripGap a c U x s := by
  have hB : 0 ≤ Bg := le_trans (by unfold stripCenterGradSq; positivity) hg
  refine le_trans ?_ (stripGap_center_lower ha hU hU' hm hg hp)
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (η * stripCenterDist x s - √Bg), sq_sqrt hB]

end DelaunayDirect.EndRegions
