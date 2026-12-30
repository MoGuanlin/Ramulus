module

public import DelaunayDirect.UpperDirect.ReadingRegularity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set MeasureTheory ProfileNegative

namespace ODERootData

variable (R : ODERootData)

def wDifferential (a r : ℝ) : ℝ :=
  R.profileDifferential a r (R.w a r) (deriv (fun b => R.w b r) a) (deriv (R.w a) r)

theorem deriv_w_angle_reflect (a r : ℝ) :
    deriv (fun b => R.w b (-r)) (π - a) = deriv (fun b => R.w b r) a := by
  simpa only [R.w_reflect, deriv.fun_neg, neg_inj] using
    (deriv_comp_const_sub (fun b => R.w b (-r)) π a).symm

theorem deriv_w_position_reflect (a r : ℝ) :
    deriv (R.w (π - a)) (-r) = deriv (R.w a) r := by
  simpa only [R.w_reflect, deriv.fun_neg, neg_inj] using
    (deriv_comp_neg (R.w (π - a)) r).symm

theorem wDifferential_reflect (a r : ℝ) :
    R.wDifferential (π - a) (-r) = R.wDifferential a r := by
  rw [wDifferential, wDifferential, R.w_reflect, R.deriv_w_angle_reflect,
    R.deriv_w_position_reflect, profileDifferential, profileDifferential, sin_pi_sub, cos_pi_sub]
  ring

theorem wDifferential_nonneg_iff (a r : ℝ) :
    0 ≤ R.wDifferential a r ↔
      1 - cos a * R.w a r - sin a * deriv (fun b => R.w b r) a +
        cos a * (r - cos a) * deriv (R.w a) r ≤
      sin a * (1 - cos a * r) * √(R.U_star ^ 2 - deriv (R.w a) r ^ 2) := by
  rw [wDifferential, profileDifferential]
  constructor <;> intro h <;> linarith only [h]

end ODERootData

namespace DirectUpperNumericCert

open ODERootData

variable {R : ODERootData} (C : DirectUpperNumericCert R) {a r t : ℝ}
include C

theorem hasDerivAt_w_position_pos (a : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (R.w a) (positionSlope (min (π - a) (π / 2)) (R.profileQSlope t)) t :=
  (C.hasDerivWithinAt_w_position_pos a (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

theorem hasDerivAt_w_position_neg (a : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (R.w a) (positionSlope (min a (π / 2)) (R.profileQSlope t)) (-t) :=
  (C.hasDerivWithinAt_w_position_neg a (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds (neg_lt_neg ht.2) (neg_lt_zero.mpr ht.1))

theorem differentiableAt_w_position (a : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) (hne : r ≠ 0) :
    DifferentiableAt ℝ (R.w a) r := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [neg_neg] using
      (C.hasDerivAt_w_position_neg a ⟨neg_pos.mpr h, neg_lt.mp hr.1⟩).differentiableAt
  · exact (C.hasDerivAt_w_position_pos a ⟨h, hr.2⟩).differentiableAt

theorem abs_deriv_w_position_le (ha : a ∈ Icc 0 π) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    |deriv (R.w a) r| ≤ 1.238 := by
  have h := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2) (C.lipschitzOnWith_w_position ha)
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal 1.238 (by norm_num)] using h

theorem w_radicand_pos (ha : a ∈ Icc 0 π) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < R.U_star ^ 2 - deriv (R.w a) r ^ 2 := by
  rw [sub_pos, sq_lt_sq, abs_of_pos R.price_pos]
  exact (C.abs_deriv_w_position_le ha hr).trans_lt R.profileSlopeBound_lt_price

omit C in
private theorem differentiableAt_clipped_sin (a : ℝ) :
    DifferentiableAt ℝ (fun b => sin (min b (π / 2))) a := by
  have left (h : a ≤ π / 2) :
      HasDerivWithinAt (fun b => sin (min b (π / 2))) (cos a) (Iic (π / 2)) a :=
    (hasDerivAt_sin a).hasDerivWithinAt.congr_of_mem
      (fun _ hb => congrArg sin (min_eq_left hb)) h
  have right (h : π / 2 ≤ a) :
      HasDerivWithinAt (fun b => sin (min b (π / 2))) 0 (Ici (π / 2)) a :=
    (hasDerivAt_const a (sin (π / 2))).hasDerivWithinAt.congr_of_mem
      (fun _ hb => congrArg sin (min_eq_right hb)) h
  rcases lt_trichotomy a (π / 2) with h | rfl | h
  · exact ((left h.le).hasDerivAt (Iic_mem_nhds h)).differentiableAt
  · have hl := left le_rfl
    rw [cos_pi_div_two] at hl
    have hd := hl.union (right le_rfl)
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hd
    exact hd.differentiableAt
  · exact ((right h.le).hasDerivAt (Ici_mem_nhds h)).differentiableAt

private theorem differentiableAt_w_neg (a : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 0) :
    DifferentiableAt ℝ (Function.uncurry R.w) (a, r) := by
  have hx : DifferentiableAt ℝ (fun p : ℝ × ℝ => sin (min p.1 (π / 2)) ^ 5) (a, r) :=
    ((differentiableAt_clipped_sin a).pow 5).comp (a, r) differentiableAt_fst
  have ht : -r ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hr.2, neg_lt.mp hr.1⟩
  have hm : DifferentiableAt ℝ R.profileExcess (-r) :=
    (C.hasDerivAt_profileQ ht).differentiableAt.sub differentiableAt_id
  have hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => -p.2) (a, r) := differentiableAt_snd.fun_neg
  refine (differentiableAt_snd.fun_sub (hx.fun_mul (hm.comp (a, r) hs))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt (Iio_mem_nhds hr.2)] with p hp
  simpa only [Function.uncurry, Function.comp_apply, value, neg_neg] using
    R.w_neg_eq_value p.1 (neg_nonneg.mpr (le_of_lt hp))

theorem differentiableAt_w (a : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) (hne : r ≠ 0) :
    DifferentiableAt ℝ (Function.uncurry R.w) (a, r) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact C.differentiableAt_w_neg a ⟨hr.1, h⟩
  have hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => (π - p.1, -p.2)) (a, r) :=
    (differentiableAt_fst.const_sub π).prodMk differentiableAt_snd.fun_neg
  have hd := C.differentiableAt_w_neg (π - a) ⟨neg_lt_neg hr.2, neg_lt_zero.mpr h⟩
  simpa only [Function.comp_def, Function.uncurry, R.w_reflect, neg_neg] using!
    (hd.comp (a, r) hs).fun_neg

theorem profileDifferential_Q (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ R.profileDifferential a t (R.profileQ t) 0 (R.profileQSlope t) := by
  rcases le_total t R.profileD with h | h
  · rw [R.profileQ_eq_poly h, R.profileQSlope_eq_poly h, R.profileDifferential_poly]
    exact C.profileF_nonneg ha ⟨ht.1, h⟩
  · rw [C.profileQ_eq_h h, C.profileQSlope_eq_hSlope h]
    exact C.profileDifferential_h ha (R.profileD_subset_positions ⟨h, ht.2⟩)

theorem profileNegD_Q (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ R.profileNegD a t (R.profileQSlope t) (R.profileExcess t) ∧
      (R.profileNegD a t (R.profileQSlope t) (R.profileExcess t) = 0 ↔ a = 0) := by
  unfold profileExcess
  rcases le_total t R.profileD with h | h
  · rw [R.profileQ_eq_poly h, R.profileQSlope_eq_poly h]
    exact C.profileNegativeDifferential.profileNegD_poly ha ⟨ht.1, h⟩
  · rw [C.profileQ_eq_h h, C.profileQSlope_eq_hSlope h]
    exact C.profileNegD_h ha ⟨h, ht.2⟩

theorem wDifferential_first_pos (ha : a ≤ π / 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    R.wDifferential a t = R.profileDifferential a t (R.profileQ t) 0 (R.profileQSlope t) := by
  have h : π / 2 ≤ π - a := by linarith only [ha]
  rw [wDifferential, R.w_first_pos ha ht.1.le, (R.hasDerivAt_w_angle_pos a ht.1.le).deriv,
    (C.hasDerivAt_w_position_pos a ht).deriv, min_eq_right h]
  simp [angleSlope, positionSlope]

theorem wDifferential_first_neg (ha : a ≤ π / 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    R.wDifferential a (-t) = R.profileNegD a t (R.profileQSlope t) (R.profileExcess t) := by
  rw [wDifferential, R.w_first_neg ha ht.1.le, (R.hasDerivAt_w_angle_neg a ht.1.le).deriv,
    (C.hasDerivAt_w_position_neg a ht).deriv, min_eq_left ha, profileNegD]

theorem wDifferential_first_nonneg (ha : a ∈ Icc 0 (π / 2)) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hne : r ≠ 0) : 0 ≤ R.wDifferential a r := by
  rcases lt_or_gt_of_ne hne with h | h
  · have ht : -r ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr h, neg_lt.mp hr.1⟩
    rw [← neg_neg r, C.wDifferential_first_neg ha.2 ht]
    exact (C.profileNegD_Q ha (Ioo_subset_Icc_self ht)).1
  · have ht : r ∈ Ioo (0 : ℝ) 1 := ⟨h, hr.2⟩
    rw [C.wDifferential_first_pos ha.2 ht]
    exact C.profileDifferential_Q ha (Ioo_subset_Icc_self ht)

theorem wDifferential_nonneg (ha : a ∈ Icc 0 π) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hne : r ≠ 0) : 0 ≤ R.wDifferential a r := by
  rcases le_total a (π / 2) with h | h
  · exact C.wDifferential_first_nonneg ⟨ha.1, h⟩ hr hne
  rw [← R.wDifferential_reflect a r]
  exact C.wDifferential_first_nonneg ⟨sub_nonneg.mpr ha.2, by linarith only [h]⟩
    ⟨neg_lt_neg hr.2, neg_lt.mp hr.1⟩ (neg_ne_zero.mpr hne)

omit C in
private theorem ae_w_interior :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
      p.1 ∈ Ioo 0 π ∧ p.2 ∈ Ioo (-1 : ℝ) 1 ∧ p.2 ≠ 0 := by
  rw [ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod]
  have h : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : ℝ))
  exact h.mono fun _ hne hp => ⟨hp.1, hp.2, hne⟩

theorem w_partials_ae :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
      DifferentiableAt ℝ (Function.uncurry R.w) p ∧
      DifferentiableAt ℝ (fun b => R.w b p.2) p.1 ∧ DifferentiableAt ℝ (R.w p.1) p.2 ∧
      0 < R.U_star ^ 2 - deriv (R.w p.1) p.2 ^ 2 :=
  ae_w_interior.mono fun p ⟨ha, hr, hne⟩ =>
    ⟨C.differentiableAt_w p.1 hr hne, R.differentiable_w_angle p.2 p.1,
      C.differentiableAt_w_position p.1 hr hne, C.w_radicand_pos (Ioo_subset_Icc_self ha) hr⟩

theorem wDifferential_ae :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
      0 ≤ R.wDifferential p.1 p.2 :=
  ae_w_interior.mono fun _ ⟨ha, hr, hne⟩ =>
    C.wDifferential_nonneg (Ioo_subset_Icc_self ha) hr hne

theorem w_saturated_differential_ae :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
      1 - cos p.1 * R.w p.1 p.2 - sin p.1 * deriv (fun b => R.w b p.2) p.1 +
        cos p.1 * (p.2 - cos p.1) * deriv (R.w p.1) p.2 ≤
      sin p.1 * (1 - cos p.1 * p.2) * √(R.U_star ^ 2 - deriv (R.w p.1) p.2 ^ 2) :=
  C.wDifferential_ae.mono fun p h => (R.wDifferential_nonneg_iff p.1 p.2).mp h

end DirectUpperNumericCert

end DelaunayDirect
