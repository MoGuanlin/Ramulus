module

public import DelaunayStretch.NumericInterface.RegularDifferential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration
open scoped Topology

namespace Calibration

def smoothAngles : Set ℝ := Icc (-0.31) 0.806

def clipAngle (z : ℝ) : ℝ := max (-0.31) (min 0.806 z)

theorem clipAngle_eq {z : ℝ} (hz : z ∈ smoothAngles) : clipAngle z = z := by
  rw [clipAngle, min_eq_right hz.2, max_eq_right hz.1]

theorem neg_mem_pricePhases {z : ℝ} (hz : z ∈ smoothAngles) : -z ∈ pricePhases :=
  ⟨by linarith [hz.2], neg_le.mp hz.1⟩

theorem smoothAngles_subset : smoothAngles ⊆ Icc (-(π / 2)) (π / 2) :=
  Icc_subset_Icc (by linarith [one_le_pi_div_two]) (by linarith [one_le_pi_div_two])

private theorem le_affine_of_le_deriv {P M : ℝ → ℝ} {a b m c v : ℝ}
    (hd : ∀ x, HasDerivAt P (M x) x) (hm : ∀ x ∈ Icc a b, m ≤ M x)
    (hb : P b ≤ c + m * b) (hv : v ∈ Icc a b) : P v ≤ c + m * v := by
  have hp : Differentiable ℝ P := fun x => (hd x).differentiableAt
  have hs := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hp.continuous.continuousOn
    hp.differentiableOn (fun x hx => (hm x (interior_subset hx)).trans_eq (hd x).deriv.symm)
    v hv b (right_mem_Icc.mpr (hv.1.trans hv.2)) hv.2
  linarith only [hs, hb]

end Calibration

namespace ODERootData

variable (R : ODERootData) {z : ℝ}

def A (z : ℝ) : ℝ :=
  R.smoothA (clipAngle z) + 2 * R.U_star * max 0 (sin (clipAngle z) - sin z)

theorem A_eq_smoothA (hz : z ∈ smoothAngles) : R.A z = R.smoothA z := by
  simp [A, clipAngle_eq hz]

theorem eventuallyEq_A_smoothA (hz : z ∈ Ioo (-0.31 : ℝ) 0.806) :
    R.A =ᶠ[𝓝 z] R.smoothA :=
  (isOpen_Ioo.eventually_mem hz).mono fun _ hw => R.A_eq_smoothA (Ioo_subset_Icc_self hw)

theorem A_eq_left (hz : z ∈ Icc (-(π / 2)) (-0.31)) :
    R.A z = R.smoothA (-0.31) + 2 * R.U_star * (sin (-0.31) - sin z) := by
  have hs := sin_le_sin_of_le_of_le_pi_div_two hz.1 (by linarith [one_le_pi_div_two]) hz.2
  rw [A, clipAngle, max_eq_left ((min_le_right _ _).trans hz.2), max_eq_right (sub_nonneg.mpr hs)]

theorem A_eq_right (hz : z ∈ Icc 0.806 (π / 2)) : R.A z = R.smoothA 0.806 := by
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [one_le_pi_div_two]) hz.2 hz.1
  rw [A, clipAngle, min_eq_left hz.1, max_eq_right (by norm_num : (-0.31 : ℝ) ≤ 0.806),
    max_eq_left (sub_nonpos.mpr hs), mul_zero, add_zero]

theorem A_neg_pi_div_two :
    R.A (-(π / 2)) = R.smoothA (-0.31) + 2 * R.U_star * (sin (-0.31) + 1) := by
  rw [R.A_eq_left ⟨le_rfl, by linarith [one_le_pi_div_two]⟩, sin_neg (π / 2), sin_pi_div_two,
    sub_neg_eq_add]

theorem A_D : R.A R.D = 0 := by
  have hD : R.D ∈ smoothAngles := ⟨by linarith [R.D_mem.1], by linarith [R.D_bounds.2]⟩
  rw [R.A_eq_smoothA hD, smoothA, R.f_start]
  ring

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {v z : ℝ}
include C

theorem strictConcaveOn_analyticPrice : StrictConcaveOn ℝ R.analyticRange R.analyticPrice :=
  strictConcaveOn_of_deriv2_neg' (convex_Icc _ _)
    (fun _ h => (C.hasDerivAt_analyticPrice h).continuousAt.continuousWithinAt)
    fun _ h => C.deriv2_analyticPrice_neg h

theorem analyticPrice_le_tangent (hz : z ∈ smoothAngles) (hv : v ∈ R.analyticRange) :
    R.analyticPrice v ≤ R.f (-z) + R.U_star * sin z * v := by
  have hθ := neg_mem_pricePhases hz
  have ht := C.Λ_mem_analyticRange hθ
  refine (le_tangent_of_concaveOn C.strictConcaveOn_analyticPrice.concaveOn ht hv
    (C.hasDerivAt_analyticPrice ht)).trans_eq ?_
  rw [C.analyticPrice_Λ hθ, C.phaseOf_Λ hθ, sin_neg]
  ring

theorem regularPrice_le_tangent (hz : z ∈ smoothAngles) (hv : v ∈ Icc (-1) R.b_star) :
    R.g v ≤ R.f (-z) + R.U_star * sin z * v := by
  have hs : R.U_star * sin z ≤ R.U_star * sin 0.806 :=
    mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two (smoothAngles_subset hz).1
      (by linarith [one_le_pi_div_two]) hz.2) R.U_star_pos.le
  have hb : R.b_star ∈ R.analyticRange :=
    C.price_subset_analyticRange ⟨le_rfl, C.b_star_lt_one.le⟩
  have hp (x : ℝ) (hx : x ∈ Icc (-0.42) R.b_star) :
      R.polyPrice x ≤ R.f (-z) + R.U_star * sin z * x := by
    refine le_affine_of_le_deriv R.hasDerivAt_polyPrice ?_ ?_ hx
    · exact fun y hy => hs.trans (C.poly_slope_tip_check y ⟨hy.1, hy.2.trans C.b_star_mem.2.le⟩).1.le
    · rw [C.polyPrice_b_star]
      exact C.analyticPrice_le_tangent hz hb
  rcases Icc_subset_Icc_union_Icc (b := -0.42) hv with h | h
  · rw [R.g_eq_linePrice h.2]
    refine le_affine_of_le_deriv (M := fun _ => 1.18) R.hasDerivAt_linePrice
      (fun _ _ => hs.trans C.line_slope_check.2.2.le) ?_ h
    rw [R.linePrice_join]
    exact hp _ ⟨le_rfl, C.join_lt_b_star.le⟩
  · rw [R.g_eq_polyPrice h]
    exact hp v h

theorem smooth_support (hv : v ∈ Icc (-1 : ℝ) 1) (hz : z ∈ smoothAngles) :
    1 + R.g v - R.U_star * (1 + v) * sin z ≤ R.smoothA z := by
  have ht : R.g v ≤ R.f (-z) + R.U_star * sin z * v := by
    rcases Icc_subset_Icc_union_Icc (b := R.b_star) hv with h | h
    · exact C.regularPrice_le_tangent hz h
    · rw [C.g_eq_analyticPrice h.1]
      exact C.analyticPrice_le_tangent hz (C.price_subset_analyticRange h)
  unfold ODERootData.smoothA
  linarith only [ht]

theorem support (hv : v ∈ Icc (-1 : ℝ) 1) (hz : |z| ≤ π / 2) :
    1 + R.g v - R.U_star * (1 + v) * sin z ≤ R.A z := by
  have h : z ∈ Icc (-(π / 2)) (π / 2) := abs_le.mp hz
  rcases Icc_subset_Icc_union_Icc (b := -0.31) h with hl | h
  · rw [R.A_eq_left hl]
    have hs := sin_le_sin_of_le_of_le_pi_div_two hl.1 (by linarith [one_le_pi_div_two]) hl.2
    have hu : R.U_star * (1 + v) ≤ 2 * R.U_star := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith [hv.2]) R.U_star_pos.le
    have h0 : (-0.31 : ℝ) ∈ smoothAngles := by norm_num [smoothAngles]
    linarith only [C.smooth_support hv h0, mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hs)]
  rcases Icc_subset_Icc_union_Icc (b := 0.806) h with h | hr
  · rw [R.A_eq_smoothA h]
    exact C.smooth_support hv h
  · rw [R.A_eq_right hr]
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [one_le_pi_div_two]) hr.2 hr.1
    have hu := mul_nonneg R.U_star_pos.le (show 0 ≤ 1 + v by linarith [hv.1])
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hu) _).trans
      (C.smooth_support hv (by norm_num [smoothAngles]))

private theorem hasDerivAt_smoothA_of_grid (hz : -z ∈ phaseGrid) :
    HasDerivAt R.smoothA (-R.U_star * cos z * (1 + R.Λ (-z))) z := by
  have hf := (C.hasDerivAt_f hz).comp z (hasDerivAt_neg' z)
  refine ((hf.const_add 1).sub ((hasDerivAt_sin z).const_mul R.U_star)).congr_deriv ?_
  rw [cos_neg]
  ring

theorem hasDerivAt_smoothA (hz : z ∈ smoothAngles) :
    HasDerivAt R.smoothA (-R.U_star * cos z * (1 + R.Λ (-z))) z :=
  C.hasDerivAt_smoothA_of_grid (pricePhases_subset_grid (neg_mem_pricePhases hz))

theorem hasDerivAt_deriv_smoothA (hz : z ∈ smoothAngles) :
    HasDerivAt (deriv R.smoothA)
      (R.U_star * (sin z * (1 + R.Λ (-z)) + cos z * deriv R.Λ (-z))) z := by
  have hθ := neg_mem_pricePhases hz
  have he : deriv R.smoothA =ᶠ[𝓝 z] fun w => -R.U_star * cos w * (1 + R.Λ (-w)) := by
    have hn : ContinuousAt (fun w : ℝ => -w) z := continuousAt_id.neg
    have hg := hn.eventually_mem (mem_interior_iff_mem_nhds.mp (pricePhases_subset_interior hθ))
    exact hg.mono fun _ hw => (C.hasDerivAt_smoothA_of_grid hw).deriv
  have hl := (C.hasDerivAt_Λ hθ).differentiableAt.hasDerivAt.comp z (hasDerivAt_neg' z)
  have hd := ((hasDerivAt_cos z).const_mul (-R.U_star)).mul (hl.const_add 1)
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem hasDerivAt_A (hz : z ∈ Ioo (-0.31 : ℝ) 0.806) :
    HasDerivAt R.A (-R.U_star * cos z * (1 + R.Λ (-z))) z :=
  (C.hasDerivAt_smoothA (Ioo_subset_Icc_self hz)).congr_of_eventuallyEq
    (R.eventuallyEq_A_smoothA hz)

theorem hasDerivAt_deriv_A (hz : z ∈ Ioo (-0.31 : ℝ) 0.806) :
    HasDerivAt (deriv R.A)
      (R.U_star * (sin z * (1 + R.Λ (-z)) + cos z * deriv R.Λ (-z))) z :=
  (C.hasDerivAt_deriv_smoothA (Ioo_subset_Icc_self hz)).congr_of_eventuallyEq
    (R.eventuallyEq_A_smoothA hz).deriv

theorem strictAntiOn_smoothA : StrictAntiOn R.smoothA smoothAngles := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ h => (C.hasDerivAt_smoothA h).continuousAt.continuousWithinAt) ?_
  intro z hz
  have h := interior_subset hz
  have hθ := neg_mem_pricePhases h
  have hu := R.normalizer_pos (pricePhases_subset_grid hθ)
  rw [cos_neg] at hu
  have hv := (C.Λ_mem_analyticRange hθ).1
  rw [(C.hasDerivAt_smoothA h).deriv, neg_mul, neg_mul]
  exact neg_neg_of_pos (mul_pos hu (by linarith [C.b_star_mem.1]))

theorem antitoneOn_A : AntitoneOn R.A (Icc (-(π / 2)) (π / 2)) := by
  have h₀ : -(π / 2) ≤ (-0.31 : ℝ) := by linarith [one_le_pi_div_two]
  have h₁ : (0.806 : ℝ) ≤ π / 2 := by linarith [one_le_pi_div_two]
  have hl : AntitoneOn R.A (Icc (-(π / 2)) (-0.31)) := by
    intro x hx y hy hxy
    rw [R.A_eq_left hx, R.A_eq_left hy]
    have hs := sin_le_sin_of_le_of_le_pi_div_two hx.1 (hy.2.trans (by linarith)) hxy
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hs _)
      (mul_nonneg (by norm_num) R.U_star_pos.le))
  have hm : AntitoneOn R.A smoothAngles := by
    intro x hx y hy hxy
    rw [R.A_eq_smoothA hx, R.A_eq_smoothA hy]
    exact C.strictAntiOn_smoothA.antitoneOn hx hy hxy
  have hr : AntitoneOn R.A (Icc 0.806 (π / 2)) := by
    intro x hx y hy _
    rw [R.A_eq_right hx, R.A_eq_right hy]
  have hlm : AntitoneOn R.A (Icc (-(π / 2)) 0.806) :=
    (hl.union_right hm (isGreatest_Icc h₀) (isLeast_Icc (by norm_num))).mono Icc_subset_Icc_union_Icc
  exact (hlm.union_right hr (isGreatest_Icc (by linarith)) (isLeast_Icc h₁)).mono
    Icc_subset_Icc_union_Icc

theorem A_neg_pi_div_two_lt_six : R.A (-(π / 2)) < 6 :=
  R.A_neg_pi_div_two.trans_lt C.small_y_check

theorem A_lt_six (hz : |z| ≤ π / 2) : R.A z < 6 := by
  have h : z ∈ Icc (-(π / 2)) (π / 2) := abs_le.mp hz
  exact (C.antitoneOn_A (left_mem_Icc.mpr (h.1.trans h.2)) h h.1).trans_lt
    C.A_neg_pi_div_two_lt_six

end UpperNumericCertificate
end DelaunayStretch
