module

public import DelaunayDirect.UpperDirect.PositionProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.WLOG

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set ProfileNegative

namespace ODERootData

variable (R : ODERootData) {t : ℝ}

theorem w_neg_eq_value (a : ℝ) (ht : 0 ≤ t) :
    R.w a (-t) = value (min a (π / 2)) t (R.profileExcess t) := by
  rcases le_total a (π / 2) with h | h
  · rw [min_eq_left h, R.w_first_neg h ht]
  · rw [min_eq_right h, R.w_second_neg h ht, value, sin_pi_div_two, one_pow, one_mul,
      profileExcess]
    linarith

theorem hasDerivAt_w_angle_neg (a : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun b => R.w b (-t)) (angleSlope (min a (π / 2)) (R.profileExcess t)) a := by
  have left (h : a ≤ π / 2) :
      HasDerivWithinAt (fun b => R.w b (-t)) (angleSlope (min a (π / 2)) (R.profileExcess t))
        (Iic (π / 2)) a := by
    rw [min_eq_left h]
    exact (hasDerivAt_value_angle a t _).hasDerivWithinAt.congr_of_mem
      (fun _ hb => R.w_first_neg hb ht) h
  have right (h : π / 2 ≤ a) :
      HasDerivWithinAt (fun b => R.w b (-t)) (angleSlope (min a (π / 2)) (R.profileExcess t))
        (Ici (π / 2)) a := by
    rw [min_eq_right h, angleSlope, cos_pi_div_two, mul_zero, zero_mul]
    exact (hasDerivAt_const a (-R.profileQ t)).hasDerivWithinAt.congr_of_mem
      (fun _ hb => R.w_second_neg hb ht) h
  rcases lt_trichotomy a (π / 2) with h | rfl | h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · have hd := (left le_rfl).union (right le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hd
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

theorem hasDerivAt_w_angle_pos (a : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun b => R.w b t)
      (angleSlope (min (π - a) (π / 2)) (R.profileExcess t)) a := by
  have hd := (R.hasDerivAt_w_angle_neg (π - a) ht).comp a ((hasDerivAt_id' a).const_sub π)
  simpa only [Function.comp_def, R.w_reflect, neg_neg, mul_neg, mul_one] using hd.fun_neg

theorem differentiable_w_angle (r : ℝ) : Differentiable ℝ (fun b => R.w b r) := by
  intro a
  rcases le_total 0 r with h | h
  · exact (R.hasDerivAt_w_angle_pos a h).differentiableAt
  · simpa only [neg_neg] using
      (R.hasDerivAt_w_angle_neg a (neg_nonneg.mpr h)).differentiableAt

end ODERootData

namespace DirectUpperNumericCert

variable {R : ODERootData} (C : DirectUpperNumericCert R) {a b r s t : ℝ}
include C

theorem angleSlope_mem (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc (0 : ℝ) 1) :
    angleSlope a (R.profileExcess t) ∈ Icc (-0.74) 0 := by
  have hm : R.profileExcess t ≤ 0.148 := by linarith only [C.profileExcess_le ht, ht.2]
  have hs := pow_nonneg (ProfileNegative.sin_nonneg ha) 4
  have hc := ProfileNegative.cos_nonneg ha
  have hp := C.profileExcess_nonneg ht
  have hu := mul_le_mul (pow_le_one₀ (ProfileNegative.sin_nonneg ha) (sin_le_one a) (n := 4))
    (cos_le_one a) hc zero_le_one
  rw [angleSlope]
  constructor
  · linarith only [mul_le_mul hu hm hp (by norm_num)]
  · linarith only [mul_nonneg (mul_nonneg hs hc) hp]

theorem deriv_w_angle_mem (ha : a ∈ Icc 0 π) (hr : r ∈ Icc (-1 : ℝ) 1) :
    deriv (fun b => R.w b r) a ∈ Icc (-0.74) 0 := by
  rcases le_total 0 r with h | h
  · rw [(R.hasDerivAt_w_angle_pos a h).deriv]
    exact C.angleSlope_mem ⟨le_min (sub_nonneg.mpr ha.2) pi_div_two_pos.le, min_le_right _ _⟩
      ⟨h, hr.2⟩
  · have hd := (R.hasDerivAt_w_angle_neg a (neg_nonneg.mpr h)).deriv
    rw [neg_neg] at hd
    rw [hd]
    exact C.angleSlope_mem ⟨le_min ha.1 pi_div_two_pos.le, min_le_right _ _⟩
      ⟨neg_nonneg.mpr h, neg_le.mp hr.1⟩

theorem antitoneOn_w_angle (hr : r ∈ Icc (-1 : ℝ) 1) :
    AntitoneOn (fun a => R.w a r) (Icc 0 π) :=
  antitoneOn_of_deriv_nonpos (convex_Icc _ _) (R.differentiable_w_angle r).continuous.continuousOn
    (R.differentiable_w_angle r).differentiableOn
    fun _ ha => (C.deriv_w_angle_mem (interior_subset ha) hr).2

theorem abs_w_sub_angle_le (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (hr : r ∈ Icc (-1 : ℝ) 1) : |R.w a r - R.w b r| ≤ 0.74 * |a - b| := by
  have bound (x : ℝ) (hx : x ∈ Icc 0 π) : ‖deriv (fun y => R.w y r) x‖ ≤ 0.74 := by
    obtain ⟨hl, hu⟩ := C.deriv_w_angle_mem hx hr
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hl, hu.trans (by norm_num)⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => R.differentiable_w_angle r x) bound hb ha

theorem hasDerivWithinAt_w_position_neg (a : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (R.w a) (positionSlope (min a (π / 2)) (R.profileQSlope t))
      (Icc (-1) 0) (-t) := by
  have hd := hasDerivWithinAt_value_position (min a (π / 2)) (C.hasDerivWithinAt_profileQ ht)
  refine (hd.mono ?_).congr_of_mem ?_ ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩
  · exact fun _ hx => ⟨neg_nonneg.mpr hx.2, neg_le.mp hx.1⟩
  · intro x hx
    simpa only [neg_neg, ODERootData.profileExcess] using
      R.w_neg_eq_value a (neg_nonneg.mpr hx.2)

theorem hasDerivWithinAt_w_position_pos (a : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (R.w a) (positionSlope (min (π - a) (π / 2)) (R.profileQSlope t))
      (Icc 0 1) t := by
  have hs : MapsTo (fun x : ℝ => -x) (Icc 0 1) (Icc (-1) 0) :=
    fun _ hx => ⟨neg_le_neg hx.2, neg_nonpos.mpr hx.1⟩
  have hd := (C.hasDerivWithinAt_w_position_neg (π - a) ht).comp t
    (hasDerivAt_id' t).fun_neg.hasDerivWithinAt hs
  simpa only [Function.comp_def, R.w_reflect, neg_neg, mul_neg, mul_one] using hd.fun_neg

theorem abs_w_sub_pos_le (ha : a ∈ Icc 0 π) (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : |R.w a r - R.w a s| ≤ 1.238 * |r - s| := by
  have hm : min (π - a) (π / 2) ∈ Icc 0 (π / 2) :=
    ⟨le_min (sub_nonneg.mpr ha.2) pi_div_two_pos.le, min_le_right _ _⟩
  have bound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖positionSlope (min (π - a) (π / 2)) (R.profileQSlope x)‖ ≤ 1.238 := by
    obtain ⟨hl, hu⟩ := positionSlope_mem hm (C.profileQSlope_mem hx)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) hl, hu⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hx => C.hasDerivWithinAt_w_position_pos a hx) bound hs hr

theorem abs_w_sub_neg_le (ha : a ∈ Icc 0 π) (hr : r ∈ Icc (-1 : ℝ) 0)
    (hs : s ∈ Icc (-1 : ℝ) 0) : |R.w a r - R.w a s| ≤ 1.238 * |r - s| := by
  have h := C.abs_w_sub_pos_le (a := π - a) (r := -s) (s := -r)
    ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩ ⟨neg_nonneg.mpr hs.2, neg_le.mp hs.1⟩
    ⟨neg_nonneg.mpr hr.2, neg_le.mp hr.1⟩
  simpa only [R.w_reflect, neg_sub_neg] using h

theorem abs_w_sub_position_le (ha : a ∈ Icc 0 π) (hr : r ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) : |R.w a r - R.w a s| ≤ 1.238 * |r - s| := by
  wlog hrs : r ≤ s generalizing r s
  · rw [abs_sub_comm, abs_sub_comm r]
    exact this hs hr (le_of_not_ge hrs)
  rcases le_total 0 r with hx | hx
  · exact C.abs_w_sub_pos_le ha ⟨hx, hr.2⟩ ⟨hx.trans hrs, hs.2⟩
  rcases le_total s 0 with hy | hy
  · exact C.abs_w_sub_neg_le ha ⟨hr.1, hx⟩ ⟨hs.1, hy⟩
  calc
    _ ≤ |R.w a r - R.w a 0| + |R.w a 0 - R.w a s| := abs_sub_le _ _ _
    _ ≤ 1.238 * |r - 0| + 1.238 * |0 - s| :=
      add_le_add (C.abs_w_sub_neg_le ha ⟨hr.1, hx⟩ (right_mem_Icc.mpr neg_one_lt_zero.le))
        (C.abs_w_sub_pos_le ha (left_mem_Icc.mpr zero_le_one) ⟨hy, hs.2⟩)
    _ = _ := by
      rw [← mul_add, abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy),
        abs_of_nonpos (sub_nonpos.mpr hrs), ← neg_add, sub_add_sub_cancel]

theorem lipschitzOnWith_w_position (ha : a ∈ Icc 0 π) :
    LipschitzOnWith (Real.toNNReal 1.238) (R.w a) (Icc (-1) 1) := by
  refine LipschitzOnWith.of_dist_le' fun _ hr _ hs => ?_
  simpa only [Real.dist_eq] using C.abs_w_sub_position_le ha hr hs

theorem abs_slope_w_le (ha : a ∈ Icc 0 π) (hr : r ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) : |slope (R.w a) r s| ≤ 1.238 := by
  rw [slope_def_field, abs_div]
  exact div_le_of_le_mul₀ (abs_nonneg _) (by norm_num) (C.abs_w_sub_position_le ha hs hr)

theorem abs_slope_w_lt_price (ha : a ∈ Icc 0 π) (hr : r ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) : |slope (R.w a) r s| < R.U_star :=
  (C.abs_slope_w_le ha hr hs).trans_lt R.profileSlopeBound_lt_price

theorem abs_w_sub_le (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π) (hr : r ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    |R.w a r - R.w b s| ≤ 0.74 * |a - b| + 1.238 * |r - s| :=
  (abs_sub_le _ (R.w b r) _).trans
    (add_le_add (C.abs_w_sub_angle_le ha hb hr) (C.abs_w_sub_position_le hb hr hs))

theorem lipschitzOnWith_w :
    LipschitzOnWith (Real.toNNReal 1.978) (Function.uncurry R.w) (Icc 0 π ×ˢ Icc (-1) 1) := by
  refine LipschitzOnWith.of_dist_le' fun x hx y hy => ?_
  simp only [Function.uncurry, Prod.dist_eq, Real.dist_eq]
  refine (C.abs_w_sub_le hx.1 hy.1 hx.2 hy.2).trans ?_
  rw [show (1.978 : ℝ) = 0.74 + 1.238 by norm_num, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

theorem locallyLipschitzOn_w :
    LocallyLipschitzOn (Ioo 0 π ×ˢ Icc (-1) 1) (Function.uncurry R.w) :=
  fun _ _ => ⟨_, _, self_mem_nhdsWithin,
    C.lipschitzOnWith_w.mono (prod_mono_left Ioo_subset_Icc_self)⟩

theorem w_regularity :
    R.U_star ∈ Icc (1 : ℝ) 2 ∧
    LocallyLipschitzOn (Ioo 0 π ×ˢ Icc (-1) 1) (Function.uncurry R.w) ∧
    (∀ r ∈ Icc (-1 : ℝ) 1, AntitoneOn (fun a => R.w a r) (Ioo 0 π)) ∧
    ∀ a ∈ Ioo 0 π, R.w a (-1) = -1 ∧ R.w a 1 = 1 ∧
      ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |slope (R.w a) r s| ≤ R.U_star :=
  ⟨⟨R.price_bounds.1.le, R.price_bounds.2.le.trans (by norm_num)⟩, C.locallyLipschitzOn_w,
    fun _ hr => (C.antitoneOn_w_angle hr).mono Ioo_subset_Icc_self,
    fun a ha => ⟨C.w_neg_one a, C.w_one a,
      fun _ hr _ hs => (C.abs_slope_w_lt_price (Ioo_subset_Icc_self ha) hr hs).le⟩⟩

end DirectUpperNumericCert

end DelaunayDirect
