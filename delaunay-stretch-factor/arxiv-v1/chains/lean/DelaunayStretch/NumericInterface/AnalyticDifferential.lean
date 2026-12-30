module

public import DelaunayStretch.NumericInterface.Price
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace Calibration

variable {U θ x : ℝ} {σ : ℝ → ℝ}

theorem continuousOn_F (U θ : ℝ) : ContinuousOn (F U θ) (Ico 0 1) := by
  intro x hx
  have hd : d x ≠ 0 :=
    (sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hx.1 hx.2 (by decide : 2 ≠ 0)))).ne'
  have hc : Continuous d := by unfold d; fun_prop
  unfold F
  fun_prop (disch := exact hd)

theorem hasDerivAt_deriv_F (U θ : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (F U θ)) (H U θ x / d x ^ 5) x :=
  (hasDerivAt_Fx U θ hx).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hx).mono fun _ hy => (hasDerivAt_F U θ hy).deriv)

theorem SolvesAt.exists_H_sign_change (h : SolvesAt U σ θ) (ha : 0 < 2 + U * sin θ)
    (h₀ : 0 < H U θ 0) (h₁ : H U θ 1 < 0) :
    ∃ r ∈ Ioo 0 (σ θ), H U θ r = 0 ∧
      (∀ y ∈ Ico 0 r, 0 < H U θ y) ∧ (∀ y ∈ Ioc r 1, H U θ y < 0) := by
  have hc : Continuous (H U θ) := by unfold H; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo' h.1.1.le hc.continuousOn ⟨h.2.1, h₀⟩
  refine ⟨r, hr, he, ?_⟩
  let L (y : ℝ) := (2 + U * sin θ) * (y + r) - 3 * U * cos θ
  have hfac (y : ℝ) : H U θ y = (y - r) * L y := by
    rw [H_eq_quadratic] at he ⊢
    dsimp [L]
    linear_combination he
  have hr1 := hr.2.trans h.1.2
  rw [hfac] at h₁
  have hL (y : ℝ) (hy : y ≤ 1) : L y < 0 := by
    refine lt_of_le_of_lt ?_ (neg_of_mul_neg_right h₁ (sub_nonneg.mpr hr1.le))
    exact sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) ha.le) le_rfl
  constructor
  · intro y hy
    rw [hfac]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) (hL y (hy.2.trans hr1).le)
  · intro y hy
    rw [hfac]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (hL y hy.2)

theorem le_tangent_of_concaveOn {s : Set ℝ} {P : ℝ → ℝ} {u v m : ℝ}
    (hp : ConcaveOn ℝ s P) (hu : u ∈ s) (hv : v ∈ s) (hd : HasDerivAt P m u) :
    P v ≤ P u + m * (v - u) := by
  rcases lt_trichotomy u v with h | rfl | h
  · have hs := hp.slope_le_of_hasDerivAt hu hv h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  · have hs := hp.le_slope_of_hasDerivAt hv hu h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

private theorem le_affine_of_convexOn {P : ℝ → ℝ} {a b p q : ℝ}
    (hp : ConvexOn ℝ (Icc a b) P) (ha : P a ≤ p - a * q) (hb : P b ≤ p - b * q)
    (hx : x ∈ Icc a b) : P x ≤ p - x * q := by
  have hab := hx.1.trans hx.2
  rw [← segment_eq_Icc hab] at hx
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  refine (hp.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hu hv huv).trans ?_
  simp only [smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left ha hu)
    (mul_le_mul_of_nonneg_left hb hv)).trans_eq ?_
  linear_combination p * huv

theorem d_mem_Ico (hx : x ∈ Ioc (0 : ℝ) 1) : d x ∈ Ico (0 : ℝ) 1 := by
  refine ⟨sqrt_nonneg _, (sqrt_lt' zero_lt_one).mpr ?_⟩
  rw [one_pow]
  exact sub_lt_self _ (sq_pos_of_pos hx.1)

theorem d_d (hx : x ∈ Icc (0 : ℝ) 1) : d (d x) = x := by
  unfold d
  rw [sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)), sub_sub_cancel, sqrt_sq hx.1]

theorem sqrt_sub_sq_sin (hc : 0 ≤ U * cos θ) :
    √(U ^ 2 - (-U * sin θ) ^ 2) = U * cos θ := by
  have he : U ^ 2 - (-U * sin θ) ^ 2 = (U * cos θ) ^ 2 := by
    rw [mul_pow, neg_sq, mul_pow, cos_sq']
    ring
  rw [he, sqrt_sq hc]

end Calibration

namespace ODERootData

variable (R : ODERootData)

def differentialGap (v m c : ℝ) : ℝ :=
  d c * (1 - c * v) * √(R.U_star ^ 2 - m ^ 2) - (1 - c * R.g v + c * (v - c) * m)

theorem differentialGap_zero (v m : ℝ) :
    R.differentialGap v m 0 = √(R.U_star ^ 2 - m ^ 2) - 1 := by
  simp [differentialGap, d]

theorem differentialGap_one (v m : ℝ) :
    R.differentialGap v m 1 = -(1 - R.g v + (v - 1) * m) := by
  simp [differentialGap, d]

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {θ x v c : ℝ}
include C

theorem exists_F_inflection (hθ : θ ∈ pricePhases) :
    ∃ r ∈ Ioo 0 (R.sigma θ), H R.U_star θ r = 0 ∧
      StrictConvexOn ℝ (Icc 0 r) (F R.U_star θ) ∧ StrictConcaveOn ℝ (Ico r 1) (F R.U_star θ) := by
  have hg := pricePhases_subset_grid hθ
  have hs := C.ode θ hg
  obtain ⟨r, hr, he, hpos, hneg⟩ := hs.exists_H_sign_change (C.leading_pos θ hg)
    (C.H_zero_pos θ hg) (C.H_one_neg θ hg)
  have hr1 := hr.2.trans hs.1.2
  have hc := continuousOn_F R.U_star θ
  refine ⟨r, hr, he, ?_, ?_⟩
  · apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (hc.mono fun _ hy => ⟨hy.1, hy.2.trans_lt hr1⟩)
    rw [interior_Icc]
    intro y hy
    have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hr1⟩
    change 0 < deriv (deriv (F R.U_star θ)) y
    rw [(hasDerivAt_deriv_F _ _ hy').deriv]
    exact div_pos (hpos y (Ioo_subset_Ico_self hy)) (pow_pos (d_pos hy') _)
  · apply strictConcaveOn_of_deriv2_neg (convex_Ico _ _)
      (hc.mono fun _ hy => ⟨hr.1.le.trans hy.1, hy.2⟩)
    rw [interior_Ico]
    intro y hy
    have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hy.1, hy.2⟩
    change deriv (deriv (F R.U_star θ)) y < 0
    rw [(hasDerivAt_deriv_F _ _ hy').deriv]
    exact div_neg_of_neg_of_pos (hneg y (Ioo_subset_Ioc_self hy)) (pow_pos (d_pos hy') _)

theorem F_le_tangent (hθ : θ ∈ pricePhases) (hx : x ∈ Ico (0 : ℝ) 1) :
    F R.U_star θ x ≤ R.f θ - x * deriv R.f θ := by
  have hg := pricePhases_subset_grid hθ
  have hs := C.ode θ hg
  obtain ⟨r, hr, _, hleft, hright⟩ := C.exists_F_inflection hθ
  have htan (y : ℝ) (hy : y ∈ Ico r 1) : F R.U_star θ y ≤ R.f θ - y * deriv R.f θ := by
    refine (le_tangent_of_concaveOn hright.concaveOn ⟨hr.2.le, hs.1.2⟩ hy
      (hasDerivAt_F _ _ hs.1)).trans_eq ?_
    rw [← hs.tangent_eq, ODERootData.f, hs.hasDerivAt_f.deriv]
    ring
  rcases le_total r x with hrx | hxr
  · exact htan x ⟨hrx, hx.2⟩
  · refine le_affine_of_convexOn hleft.convexOn ?_ (htan r ⟨le_rfl, hr.2.trans hs.1.2⟩) ⟨hx.1, hxr⟩
    simp [F, d]
    linarith only [C.margin θ hg]

theorem differentialGap_Λ (hθ : θ ∈ pricePhases) (hc : c ∈ Ioc (0 : ℝ) 1) :
    R.differentialGap (R.Λ θ) (-R.U_star * sin θ) c =
      c * (R.f θ - d c * deriv R.f θ - F R.U_star θ (d c)) := by
  have hg := pricePhases_subset_grid hθ
  rw [ODERootData.differentialGap, C.g_Λ hθ, sqrt_sub_sq_sin (R.normalizer_pos hg).le,
    (C.hasDerivAt_f hg).deriv, F, d_d (Ioc_subset_Icc_self hc)]
  field_simp [hc.1.ne']
  ring

theorem analytic_differentialGap_zero_pos (hv : v ∈ R.analyticRange) :
    0 < R.differentialGap v (-R.U_star * sin (R.phaseOf v)) 0 := by
  have hg := pricePhases_subset_grid (C.phaseOf_mem hv)
  rw [R.differentialGap_zero, sqrt_sub_sq_sin (R.normalizer_pos hg).le]
  have h := C.H_one_neg _ hg
  norm_num [H] at h
  linarith only [h]

theorem analytic_differentialGap_nonneg (hv : v ∈ R.analyticRange) (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ R.differentialGap v (-R.U_star * sin (R.phaseOf v)) c := by
  rcases hc.1.eq_or_lt with rfl | hpos
  · exact (C.analytic_differentialGap_zero_pos hv).le
  have hθ := C.phaseOf_mem hv
  have hc' : c ∈ Ioc (0 : ℝ) 1 := ⟨hpos, hc.2⟩
  have he := C.differentialGap_Λ hθ hc'
  rw [C.Λ_phaseOf hv] at he
  rw [he]
  exact mul_nonneg hc.1 (sub_nonneg.mpr (C.F_le_tangent hθ (d_mem_Ico hc')))

theorem analytic_endpoint_gap (hv : v ∈ R.analyticRange) :
    0.005 < R.differentialGap v (-R.U_star * sin (R.phaseOf v)) 1 := by
  rw [R.differentialGap_one, C.g_eq_analyticPrice hv.1, ODERootData.analyticPrice]
  linarith only [C.margin _ (pricePhases_subset_grid (C.phaseOf_mem hv))]

theorem g_one_gt : 1.005 < R.g 1 := by
  have h := C.analytic_endpoint_gap (C.price_subset_analyticRange ⟨C.b_star_lt_one.le, le_rfl⟩)
  rw [R.differentialGap_one, sub_self, zero_mul, add_zero] at h
  linarith only [h]

theorem analytic_differential (hv : v ∈ Icc R.b_star 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    let m := -R.U_star * sin (R.phaseOf v)
    |m| ≤ R.U_star ∧ 1 - R.g v + (v - 1) * m ≤ -1 / 1000 ∧
      1 - c * R.g v + c * (v - c) * m ≤ √(1 - c ^ 2) * (1 - c * v) * √(R.U_star ^ 2 - m ^ 2) := by
  have hv' := C.price_subset_analyticRange hv
  refine ⟨?_, ?_, sub_nonneg.mp (C.analytic_differentialGap_nonneg hv' hc)⟩
  · rw [abs_mul, abs_neg, abs_of_pos R.U_star_pos]
    exact mul_le_of_le_one_right R.U_star_pos.le (abs_sin_le_one _)
  · have h := C.analytic_endpoint_gap hv'
    rw [R.differentialGap_one] at h
    linarith only [h]

end UpperNumericCertificate
end DelaunayStretch
