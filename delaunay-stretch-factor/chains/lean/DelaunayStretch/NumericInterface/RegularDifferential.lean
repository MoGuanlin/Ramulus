module

public import DelaunayStretch.NumericInterface.AnalyticDifferential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace Calibration

variable {U v c m g a b : ℝ} {P M N : ℝ → ℝ}

theorem differentialT_eq (v c g m : ℝ) :
    differentialT v c g m = 1 - c * g + c * (v - c) * m := by
  unfold differentialT
  ring

theorem hasDerivAt_differentialR (U : ℝ) {x y : ℝ → ℝ} {t x' y' : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hP : HasDerivAt P (M (x t)) (x t)) (hM : HasDerivAt M (N (x t)) (x t)) :
    HasDerivAt (fun s => differentialR U (x s) (y s) (P (x s)) (M (x s)))
      (differentialRv U (x t) (y t) (P (x t)) (M (x t)) (N (x t)) * x' +
       differentialRc U (x t) (y t) (P (x t)) (M (x t)) * y') t := by
  have hd := hM.comp t hx
  have hT : HasDerivAt (fun s => differentialT (x s) (y s) (P (x s)) (M (x s)))
      (y t * (x t - y t) * N (x t) * x' +
       (x t * M (x t) - P (x t) - 2 * y t * M (x t)) * y') t := by
    have h := ((hx.mul hd).sub (hP.comp t hx)).sub (hy.mul hd)
    refine ((hy.mul h).const_add 1).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    ring
  have hh := (hy.pow 2).const_sub 1
  have hj := (hy.mul hx).const_sub 1
  have hk := (hd.pow 2).const_sub (U ^ 2)
  refine ((hT.pow 2).sub ((hh.mul (hj.pow 2)).mul hk)).congr_deriv ?_
  norm_num [differentialRv, differentialRc]
  ring

theorem DifferentialBox.residual_neg (h : DifferentialBox U P M N v c a b)
    (hP : ∀ x, HasDerivAt P (M x) x) (hM : ∀ x, HasDerivAt M (N x) x) :
    differentialR U v c (P v) (M v) < 0 := by
  let x : ℝ → ℝ := AffineMap.lineMap a v
  let y : ℝ → ℝ := AffineMap.lineMap b c
  let F t := differentialR U (x t) (y t) (P (x t)) (M (x t))
  have hd (t : ℝ) : HasDerivAt F
      (differentialRv U (x t) (y t) (P (x t)) (M (x t)) (N (x t)) * (v - a) +
       differentialRc U (x t) (y t) (P (x t)) (M (x t)) * (c - b)) t :=
    hasDerivAt_differentialR U (x := x) (y := y) AffineMap.hasDerivAt_lineMap
      AffineMap.hasDerivAt_lineMap (hP _) (hM _)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F _ zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have hmem (p q : ℝ) : AffineMap.lineMap p q t ∈ uIcc p q := by
    rw [← segment_eq_uIcc]
    exact lineMap_mem_segment ℝ p q (Ioo_subset_Icc_self ht)
  have hneg := h (x t) (hmem a v) (y t) (hmem b c)
  rw [add_assoc, he, sub_zero, div_one] at hneg
  simpa [F, x, y] using hneg

theorem lt_of_differential_sign (hv : v ≤ 1) (hc : c ∈ Icc (0 : ℝ) 1) (hm : |m| ≤ U)
    (ht : differentialT v c g m < 0 ∨ differentialR U v c g m < 0) :
    1 - c * g + c * (v - c) * m < √(1 - c ^ 2) * (1 - c * v) * √(U ^ 2 - m ^ 2) := by
  have hj := sub_nonneg.mpr ((mul_le_of_le_one_right hc.1 hv).trans hc.2)
  have hr := mul_nonneg (mul_nonneg (sqrt_nonneg (1 - c ^ 2)) hj) (sqrt_nonneg (U ^ 2 - m ^ 2))
  rw [← differentialT_eq]
  rcases ht with h | h
  · exact h.trans_le hr
  refine (le_abs_self _).trans_lt ?_
  rw [← abs_of_nonneg hr, ← sq_lt_sq, mul_pow, mul_pow,
    sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hc.1 hc.2)),
    sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (hm.trans (le_abs_self U))))]
  exact sub_neg.mp h

end Calibration

namespace ODERootData

theorem line_lhs_eq (R : ODERootData) (v c : ℝ) :
    1 - c * R.linePrice v + c * (v - c) * 1.18 =
      1 - c * R.linePrice (-0.42) + c * (-0.42 - c) * 1.18 := by
  unfold linePrice
  ring

theorem opposite_sum_mixed_eq (R : ODERootData) {v : ℝ} (hv : v ∈ Icc 0.42 R.b_star) :
    R.g v + R.g (-v) = 2 * R.a_star + Q (-0.42) + Q v + 1.18 * (-v - (-0.42)) := by
  rw [R.g_eq_polyPrice ⟨by linarith [hv.1], hv.2⟩, R.g_eq_linePrice (neg_le_neg hv.1)]
  unfold polyPrice linePrice
  ring

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {v c m : ℝ}
include C

theorem poly_differential_sign (hv : v ∈ Icc (-0.42 : ℝ) 0.5) (hc : c ∈ Icc (0 : ℝ) 1) :
    differentialT v c (R.polyPrice v) (Qd v) < 0 ∨
      differentialR R.U_star v c (R.polyPrice v) (Qd v) < 0 := by
  refine (C.poly_box_check v hv c hc).imp_right ?_
  rintro ⟨a, _, b, _, h⟩
  exact h.residual_neg R.hasDerivAt_polyPrice hasDerivAt_Qd

theorem line_differential_sign (hc : c ∈ Icc (0 : ℝ) 1) :
    differentialT (-0.42) c (R.linePrice (-0.42)) 1.18 < 0 ∨
      differentialR R.U_star (-0.42) c (R.linePrice (-0.42)) 1.18 < 0 := by
  refine (C.line_box_check c hc).imp_right ?_
  rintro ⟨b, _, h⟩
  exact h.residual_neg R.hasDerivAt_linePrice (fun x => hasDerivAt_const x _)

theorem poly_differential (hv : v ∈ Icc (-0.42) R.b_star) (hc : c ∈ Icc (0 : ℝ) 1) :
    |Qd v| < R.U_star ∧ 1 - R.g v + (v - 1) * Qd v < -1 / 1000 ∧
      1 - c * R.g v + c * (v - c) * Qd v <
        √(1 - c ^ 2) * (1 - c * v) * √(R.U_star ^ 2 - Qd v ^ 2) := by
  have hv' : v ∈ Icc (-0.42 : ℝ) 0.5 := ⟨hv.1, hv.2.trans C.b_star_mem.2.le⟩
  obtain ⟨hlo, hhi, htip⟩ := C.poly_slope_tip_check v hv'
  have hs : 0 ≤ sin 0.806 :=
    sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [two_le_pi])
  have hm : |Qd v| < R.U_star := by
    rw [abs_of_pos ((mul_nonneg R.U_star_pos.le hs).trans_lt hlo)]
    exact hhi
  rw [R.g_eq_polyPrice hv]
  exact ⟨hm, htip.trans_eq (by norm_num), lt_of_differential_sign (hv.2.trans C.b_star_lt_one.le)
    hc hm.le (C.poly_differential_sign hv' hc)⟩

theorem line_differential (hv : v ≤ -0.42) (hc : c ∈ Icc (0 : ℝ) 1) :
    |(1.18 : ℝ)| < R.U_star ∧ 1 - R.g v + (v - 1) * 1.18 < -1 / 1000 ∧
      1 - c * R.g v + c * (v - c) * 1.18 <
        √(1 - c ^ 2) * (1 - c * v) * √(R.U_star ^ 2 - 1.18 ^ 2) := by
  have hm : |(1.18 : ℝ)| < R.U_star := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1.18)]
    exact C.line_slope_check.2.1
  have he := R.line_lhs_eq v 1
  simp only [one_mul] at he
  rw [R.g_eq_linePrice hv, he, R.line_lhs_eq v c]
  refine ⟨hm, C.line_tip_check.trans_eq (by norm_num), ?_⟩
  refine (lt_of_differential_sign (by norm_num) hc hm.le (C.line_differential_sign hc)).trans_le ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hv hc.1) _) (sqrt_nonneg _)) (sqrt_nonneg _)

theorem neg_join_lt_b_star : 0.42 < R.b_star := by linarith [C.b_star_mem.1]

theorem opposite_sum_poly_eq (hv : v ∈ Icc (0 : ℝ) 0.42) :
    R.g v + R.g (-v) = 2 * (R.a_star + v * v * (0.00289 + v * v * (-0.00161))) := by
  have hp : v ∈ Icc (-0.42) R.b_star :=
    ⟨(show (-0.42 : ℝ) ≤ 0 by norm_num).trans hv.1, hv.2.trans C.neg_join_lt_b_star.le⟩
  have hn : -v ∈ Icc (-0.42) R.b_star :=
    ⟨neg_le_neg hv.2, (neg_nonpos.mpr hv.1).trans (hv.1.trans hp.2)⟩
  rw [R.g_eq_polyPrice hp, R.g_eq_polyPrice hn]
  unfold ODERootData.polyPrice Q
  ring

theorem deriv_analyticPrice_lt_line (hv : v ∈ R.analyticRange) :
    deriv R.analyticPrice v < 1.18 := by
  have hθ : (-0.81 : ℝ) ∈ pricePhases := by norm_num [pricePhases]
  have h := C.strictAntiOn_deriv_analyticPrice.antitoneOn (C.Λ_mem_analyticRange hθ) hv hv.1
  rw [C.deriv_analyticPrice_Λ hθ] at h
  exact h.trans_lt C.line_slope_check.1

theorem strictAntiOn_opposite_sum :
    StrictAntiOn (fun v => R.g v + R.g (-v)) (Icc R.b_star 1) := by
  let S := fun x => R.analyticPrice x + R.linePrice (-x)
  have hd (x : ℝ) (hx : x ∈ Icc R.b_star 1) :
      HasDerivAt S (deriv R.analyticPrice x - 1.18) x := by
    have ha := (C.hasDerivAt_analyticPrice (C.price_subset_analyticRange hx)).differentiableAt
    have hl := (R.hasDerivAt_linePrice (-x)).comp x (hasDerivAt_neg' x)
    refine (ha.hasDerivAt.add hl).congr_deriv ?_
    ring
  have hs : StrictAntiOn S (Icc R.b_star 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact sub_neg.mpr (C.deriv_analyticPrice_lt_line (C.price_subset_analyticRange hx'))
  refine hs.congr ?_
  intro x hx
  dsimp only [S]
  rw [C.g_eq_analyticPrice hx.1, R.g_eq_linePrice (neg_le_neg (C.neg_join_lt_b_star.le.trans hx.1))]

theorem opposite_sum_mixed (hv : v ∈ Icc 0.42 R.b_star) :
    R.g v + R.g (-v) < -1 / 2000 := by
  rw [R.opposite_sum_mixed_eq hv]
  exact (C.mixed_check v ⟨hv.1, hv.2.trans C.b_star_mem.2.le⟩).trans_eq (by norm_num)

theorem opposite_sum_nonneg_arg (hv : v ∈ Icc (0 : ℝ) 1) :
    R.g v + R.g (-v) < -1 / 2000 := by
  rcases Icc_subset_Icc_union_Icc (b := 0.42) hv with h | h
  · rw [C.opposite_sum_poly_eq h]
    exact (C.even_check v h).trans_eq (by norm_num)
  rcases Icc_subset_Icc_union_Icc (b := R.b_star) h with h | h
  · exact C.opposite_sum_mixed h
  · exact (C.strictAntiOn_opposite_sum.antitoneOn ⟨le_rfl, C.b_star_lt_one.le⟩ h h.1).trans_lt
      (C.opposite_sum_mixed ⟨C.neg_join_lt_b_star.le, le_rfl⟩)

theorem opposite_sum (hv : v ∈ Icc (-1 : ℝ) 1) : R.g v + R.g (-v) < -1 / 2000 := by
  rcases le_total 0 v with h | h
  · exact C.opposite_sum_nonneg_arg ⟨h, hv.2⟩
  · have hn : -v ∈ Icc (0 : ℝ) 1 := ⟨neg_nonneg.mpr h, neg_le.mp hv.1⟩
    simpa only [neg_neg, add_comm] using C.opposite_sum_nonneg_arg hn

theorem incidentSlope_mem (hm : R.IncidentSlope v m) : v ∈ Icc (-1 : ℝ) 1 := by
  rcases hm with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩
  · exact ⟨hv.1, hv.2.trans (by norm_num)⟩
  · exact ⟨le_trans (by norm_num) hv.1, hv.2.trans C.b_star_lt_one.le⟩
  · exact ⟨le_trans (by linarith [C.b_star_mem.1]) hv.1, hv.2⟩

theorem differential (hm : R.IncidentSlope v m) (hc : c ∈ Icc (0 : ℝ) 1) :
    R.g v + R.g (-v) ≤ -1 / 2000 ∧ |m| ≤ R.U_star ∧ 1 - R.g v + (v - 1) * m ≤ -1 / 1000 ∧
      1 - c * R.g v + c * (v - c) * m ≤ √(1 - c ^ 2) * (1 - c * v) * √(R.U_star ^ 2 - m ^ 2) := by
  refine ⟨(C.opposite_sum (C.incidentSlope_mem hm)).le, ?_⟩
  rcases hm with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ | ⟨hv, rfl⟩
  · obtain ⟨hs, he, hd⟩ := C.line_differential hv.2 hc
    exact ⟨hs.le, he.le, hd.le⟩
  · obtain ⟨hs, he, hd⟩ := C.poly_differential hv hc
    exact ⟨hs.le, he.le, hd.le⟩
  · exact C.analytic_differential hv hc

theorem differentialGap_nonneg (hm : R.IncidentSlope v m) (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ R.differentialGap v m c :=
  sub_nonneg.mpr (C.differential hm hc).2.2.2

theorem differentialGap_one_ge (hm : R.IncidentSlope v m) :
    1 / 1000 ≤ R.differentialGap v m 1 := by
  rw [R.differentialGap_one, le_neg, ← neg_div]
  exact (C.differential hm (right_mem_Icc.mpr zero_le_one)).2.2.1

end UpperNumericCertificate
end DelaunayStretch
