module

public import DelaunayDirect.UpperDirect.OppositeWalls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {t : ℝ}

def profileQ (t : ℝ) : ℝ := if t ≤ R.profileD then R.profilePoly t else R.h t

def profileQSlope (t : ℝ) : ℝ := if t ≤ R.profileD then R.profilePolySlope t else R.hSlope t

def profileExcess (t : ℝ) : ℝ := R.profileQ t - t

theorem profileQ_eq_poly (ht : t ≤ R.profileD) : R.profileQ t = R.profilePoly t :=
  ite_eq_left ht

theorem profileQSlope_eq_poly (ht : t ≤ R.profileD) :
    R.profileQSlope t = R.profilePolySlope t :=
  ite_eq_left ht

theorem profileQ_zero : R.profileQ 0 = 0 :=
  (R.profileQ_eq_poly R.profileD_pos.le).trans R.profilePoly_zero

theorem profileQ_d : R.profileQ R.profileD = R.profileLine R.profileD :=
  (R.profileQ_eq_poly le_rfl).trans R.profilePoly_d

theorem profileQSlope_d : R.profileQSlope R.profileD = R.profileH :=
  (R.profileQSlope_eq_poly le_rfl).trans R.profilePolySlope_d

theorem profileExcess_zero : R.profileExcess 0 = 0 := by
  rw [profileExcess, R.profileQ_zero, sub_zero]

theorem profileSlopeBound_lt_price : 1.238 < R.U_star :=
  lt_trans (by norm_num) R.price_bracket.1

end ODERootData

namespace DirectUpperNumericCert

open ODERootData

variable {R : ODERootData} (C : DirectUpperNumericCert R) {t u : ℝ}
include C

theorem profileQ_eq_h (ht : R.profileD ≤ t) : R.profileQ t = R.h t := by
  rcases ht.eq_or_lt with rfl | h
  · rw [R.profileQ_d, C.h_eq_profileLine_of_le le_rfl]
  · exact ite_eq_right h.not_ge

theorem profileQSlope_eq_hSlope (ht : R.profileD ≤ t) : R.profileQSlope t = R.hSlope t := by
  rcases ht.eq_or_lt with rfl | h
  · rw [R.profileQSlope_d, C.hSlope_of_le le_rfl]
  · exact ite_eq_right h.not_ge

theorem profileQ_one : R.profileQ 1 = 1 :=
  (C.profileQ_eq_h R.profileD_lt_one.le).trans C.h_one

theorem profileExcess_one : R.profileExcess 1 = 0 := by
  rw [profileExcess, C.profileQ_one, sub_self]

theorem hasDerivWithinAt_profileQ (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt R.profileQ (R.profileQSlope t) (Icc 0 1) t := by
  rw [← Icc_union_Icc_eq_Icc R.profileD_pos.le R.profileD_lt_one.le]
  apply HasDerivWithinAt.union
  · by_cases h : t ≤ R.profileD
    · rw [R.profileQSlope_eq_poly h]
      exact (R.hasDerivAt_profilePoly t).hasDerivWithinAt.congr_of_mem
        (fun _ hx => R.profileQ_eq_poly hx.2) ⟨ht.1, h⟩
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [isClosed_Icc.closure_eq]
      exact fun hx => h hx.2
  · by_cases h : R.profileD ≤ t
    · rw [C.profileQSlope_eq_hSlope h]
      exact ((C.hasDerivWithinAt_h (R.profileD_subset_positions ⟨h, ht.2⟩)).mono
        R.profileD_subset_positions).congr_of_mem (fun _ hx => C.profileQ_eq_h hx.1) ⟨h, ht.2⟩
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [isClosed_Icc.closure_eq]
      exact fun hx => h hx.1

theorem derivWithin_profileQ (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin R.profileQ (Icc 0 1) t = R.profileQSlope t :=
  (C.hasDerivWithinAt_profileQ ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

theorem hasDerivAt_profileQ (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt R.profileQ (R.profileQSlope t) t :=
  (C.hasDerivWithinAt_profileQ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem continuousOn_profileQSlope : ContinuousOn R.profileQSlope (Icc 0 1) := by
  have hp : ContinuousOn R.profilePolySlope (Icc 0 R.profileD) :=
    fun x _ => (R.hasDerivAt_profilePolySlope x).continuousAt.continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc R.profileD_pos.le R.profileD_lt_one.le]
  exact (hp.congr (fun _ hx => R.profileQSlope_eq_poly hx.2)).union_of_isClosed
    ((C.continuousOn_hSlope.mono R.profileD_subset_positions).congr
      (fun _ hx => C.profileQSlope_eq_hSlope hx.1)) isClosed_Icc isClosed_Icc

theorem contDiffOn_profileQ : ContDiffOn ℝ 1 R.profileQ (Icc 0 1) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mpr
    ⟨fun _ ht => (C.hasDerivWithinAt_profileQ ht).differentiableWithinAt,
      C.continuousOn_profileQSlope.congr fun _ ht => C.derivWithin_profileQ ht⟩

theorem strictAntiOn_profileQSlope : StrictAntiOn R.profileQSlope (Icc 0 1) := by
  rw [← Icc_union_Icc_eq_Icc R.profileD_pos.le R.profileD_lt_one.le]
  exact (R.strictAntiOn_profilePolySlope.congr (fun _ hx => (R.profileQSlope_eq_poly hx.2).symm)).union
    (C.strictAntiOn_hSlope.congr (fun _ hx => (C.profileQSlope_eq_hSlope hx.1).symm))
    (isGreatest_Icc R.profileD_pos.le) (isLeast_Icc R.profileD_lt_one.le)

theorem strictConcaveOn_profileQ : StrictConcaveOn ℝ (Icc 0 1) R.profileQ := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) C.contDiffOn_profileQ.continuousOn
  rw [interior_Icc]
  exact (C.strictAntiOn_profileQSlope.mono Ioo_subset_Icc_self).congr
    fun _ ht => (C.hasDerivAt_profileQ ht).deriv.symm

theorem concaveOn_profileQ : ConcaveOn ℝ (Icc 0 1) R.profileQ :=
  C.strictConcaveOn_profileQ.concaveOn

theorem profileQ_profileKnot (j : Fin 65) :
    R.profileQ (R.profileKnot j) = R.profileKnotValue j := by
  simp only [profileQ, C.trace.profileKnot_le_d_iff]
  split <;> rename_i hj
  · exact (R.profileKnotValue_poly hj).symm
  · exact C.h_profileKnot (le_of_not_ge hj)

theorem profileQSlope_mem (ht : t ∈ Icc (0 : ℝ) 1) :
    R.profileQSlope t ∈ Icc (-1.074) 1.238 := by
  have hm := C.strictAntiOn_profileQSlope.antitoneOn
  have hl := hm ht (right_mem_Icc.mpr zero_le_one) ht.2
  have hu := hm (left_mem_Icc.mpr zero_le_one) ht ht.1
  rw [C.profileQSlope_eq_hSlope R.profileD_lt_one.le, C.hSlope_one] at hl
  rw [R.profileQSlope_eq_poly R.profileD_pos.le] at hu
  exact ⟨(neg_le_neg C.profileChecks.1.H_bounds.2.le).trans hl,
    hu.trans (R.profilePolySlope_bounds (left_mem_Icc.mpr R.profileD_pos.le)).2.le⟩

theorem abs_profileQSlope_le (ht : t ∈ Icc (0 : ℝ) 1) : |R.profileQSlope t| ≤ 1.238 := by
  obtain ⟨hl, hu⟩ := C.profileQSlope_mem ht
  exact abs_le.mpr ⟨le_trans (by norm_num) hl, hu⟩

theorem abs_profileQ_sub_le (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    |R.profileQ t - R.profileQ u| ≤ 1.238 * |t - u| := by
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖R.profileQSlope x‖ ≤ 1.238 :=
    fun _ hx => (Real.norm_eq_abs _).trans_le (C.abs_profileQSlope_le hx)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hx => C.hasDerivWithinAt_profileQ hx) hb hu ht

theorem profileQ_le_mul (ht : t ∈ Icc (0 : ℝ) 1) : R.profileQ t ≤ 1.238 * t := by
  have h := C.abs_profileQ_sub_le ht (left_mem_Icc.mpr zero_le_one)
  rw [R.profileQ_zero, sub_zero, sub_zero, abs_of_nonneg ht.1] at h
  exact (le_abs_self _).trans h

theorem profileQ_le_h (ht : 0 ≤ t) : R.profileQ t ≤ R.h t := by
  rcases le_total t R.profileD with h | h
  · rw [R.profileQ_eq_poly h, C.h_eq_profileLine_of_le h]
    exact R.profilePoly_le_line ht
  · exact (C.profileQ_eq_h h).le

theorem profileQ_le_line (ht : t ∈ Icc (0 : ℝ) 1) : R.profileQ t ≤ R.profileLine t :=
  (C.profileQ_le_h ht.1).trans (C.h_le_profileLine ⟨neg_one_lt_zero.le.trans ht.1, ht.2⟩)

theorem concaveOn_profileExcess : ConcaveOn ℝ (Icc 0 1) R.profileExcess :=
  C.concaveOn_profileQ.sub (convexOn_id (convex_Icc _ _))

theorem profileExcess_nonneg (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ R.profileExcess t := by
  have h := C.concaveOn_profileExcess.min_le_of_mem_Icc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ht
  rwa [R.profileExcess_zero, C.profileExcess_one, min_self] at h

theorem le_profileQ (ht : t ∈ Icc (0 : ℝ) 1) : t ≤ R.profileQ t :=
  sub_nonneg.mp (C.profileExcess_nonneg ht)

theorem profileExcess_le (ht : t ∈ Icc (0 : ℝ) 1) :
    R.profileExcess t ≤ 0.074 * (1 + t) := by
  have h := C.profileQ_le_line ht
  rw [profileLine] at h
  rw [profileExcess]
  linarith only [h, mul_le_mul_of_nonneg_right C.profileChecks.1.H_bounds.2.le
    (add_nonneg zero_le_one ht.1)]

theorem le_profileExcess (ht : t ∈ Icc R.profileD 1) :
    0.33 * (1 - t) ≤ R.profileExcess t := by
  have hs := C.concaveOn_profileQ.1
  have hv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x => 0.33 * (1 - x)) :=
    ((convexOn_const (1 : ℝ) hs).sub (concaveOn_id hs)).smul (by norm_num : (0 : ℝ) ≤ 0.33)
  have h := (C.concaveOn_profileExcess.sub hv).min_le_of_mem_Icc
    ⟨R.profileD_pos.le, R.profileD_lt_one.le⟩ (right_mem_Icc.mpr zero_le_one) ht
  refine sub_nonneg.mp ((le_min ?_ ?_).trans h)
  · rw [Pi.sub_apply, profileExcess, R.profileQ_d]
    exact sub_nonneg.mpr C.profileChecks.1.line_gap.le
  · simp [C.profileExcess_one]

end DirectUpperNumericCert

namespace ODERootData

variable (R : ODERootData) {a t : ℝ}

def wFirst (a r : ℝ) : ℝ :=
  if 0 ≤ r then R.profileQ r else ProfileNegative.value a (-r) (R.profileExcess (-r))

def w (a r : ℝ) : ℝ :=
  if a ≤ π / 2 then R.wFirst a r else -R.wFirst (π - a) (-r)

theorem wFirst_of_nonneg (a : ℝ) (ht : 0 ≤ t) : R.wFirst a t = R.profileQ t :=
  ite_eq_left ht

theorem wFirst_neg (a : ℝ) (ht : 0 ≤ t) :
    R.wFirst a (-t) = ProfileNegative.value a t (R.profileExcess t) := by
  rcases ht.eq_or_lt with rfl | h
  · simp [wFirst, R.profileQ_zero, ProfileNegative.value, R.profileExcess_zero]
  · rw [wFirst, ite_eq_right (neg_lt_zero.mpr h).not_ge, neg_neg]

theorem wFirst_pi_div_two_neg (r : ℝ) :
    R.wFirst (π / 2) (-r) = -R.wFirst (π / 2) r := by
  have h (t : ℝ) (ht : 0 ≤ t) : R.wFirst (π / 2) (-t) = -R.wFirst (π / 2) t := by
    rw [R.wFirst_neg _ ht, R.wFirst_of_nonneg _ ht, ProfileNegative.value, sin_pi_div_two,
      one_pow, one_mul, profileExcess]
    linarith
  rcases le_total 0 r with hr | hr
  · exact h r hr
  · simpa only [neg_neg] using (congrArg Neg.neg (h (-r) (neg_nonneg.mpr hr))).symm

theorem w_first (ha : a ≤ π / 2) (r : ℝ) : R.w a r = R.wFirst a r :=
  ite_eq_left ha

theorem w_second (ha : π / 2 ≤ a) (r : ℝ) : R.w a r = -R.wFirst (π - a) (-r) := by
  rcases ha.eq_or_lt with rfl | h
  · rw [R.w_first le_rfl, sub_half, R.wFirst_pi_div_two_neg, neg_neg]
  · exact ite_eq_right h.not_ge

theorem w_reflect (a r : ℝ) : R.w (π - a) (-r) = -R.w a r := by
  rcases le_total a (π / 2) with h | h
  · rw [R.w_second (by linarith only [h]), sub_sub_cancel, neg_neg, R.w_first h]
  · rw [R.w_first (by linarith only [h]), R.w_second h, neg_neg]

theorem w_first_pos (ha : a ≤ π / 2) (ht : 0 ≤ t) : R.w a t = R.profileQ t := by
  rw [R.w_first ha, R.wFirst_of_nonneg a ht]

theorem w_first_neg (ha : a ≤ π / 2) (ht : 0 ≤ t) :
    R.w a (-t) = ProfileNegative.value a t (R.profileExcess t) := by
  rw [R.w_first ha, R.wFirst_neg a ht]

theorem w_second_pos (ha : π / 2 ≤ a) (ht : 0 ≤ t) :
    R.w a t = ProfilePositive.value true a t (R.profileQ t) := by
  rw [R.w_second ha, R.wFirst_neg _ ht, ProfilePositive.value_true, profileExcess]

theorem w_second_neg (ha : π / 2 ≤ a) (ht : 0 ≤ t) : R.w a (-t) = -R.profileQ t := by
  rw [R.w_second ha, neg_neg, R.wFirst_of_nonneg _ ht]

end ODERootData

namespace DirectUpperNumericCert

open ODERootData

variable {R : ODERootData} (C : DirectUpperNumericCert R) {a r t : ℝ}
include C

theorem w_one (a : ℝ) : R.w a 1 = 1 := by
  rcases le_total a (π / 2) with h | h
  · rw [R.w_first_pos h zero_le_one, C.profileQ_one]
  · rw [R.w_second_pos h zero_le_one, C.profileQ_one, ProfilePositive.value, sub_self,
      mul_zero, add_zero]

theorem w_neg_one (a : ℝ) : R.w a (-1) = -1 := by
  simpa only [sub_sub_cancel, C.w_one] using R.w_reflect (π - a) 1

theorem w_pos_mem (ha : a ∈ Icc 0 π) (ht : t ∈ Icc (0 : ℝ) 1) :
    R.w a t ∈ Icc t (R.profileQ t) := by
  rcases le_total a (π / 2) with h | h
  · rw [R.w_first_pos h ht.1]
    exact right_mem_Icc.mpr (C.le_profileQ ht)
  rw [R.w_second_pos h ht.1, ProfilePositive.value]
  have hw := ProfilePositive.weight_mem true ha
  have hm := sub_nonneg.mpr (C.le_profileQ ht)
  exact ⟨le_add_of_nonneg_right (mul_nonneg hw.1 hm),
    by linarith only [mul_le_mul_of_nonneg_right hw.2 hm]⟩

theorem w_neg_mem (ha : a ∈ Icc 0 π) (ht : t ∈ Icc (0 : ℝ) 1) :
    R.w a (-t) ∈ Icc (-R.profileQ t) (-t) := by
  have hx := C.w_pos_mem (a := π - a) ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩ ht
  have he := R.w_reflect (π - a) t
  rw [sub_sub_cancel] at he
  rw [he]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem w_le_h (ha : a ∈ Icc 0 π) (hr : r ∈ Icc (-1 : ℝ) 1) : R.w a r ≤ R.h r := by
  rcases le_total 0 r with h | h
  · exact (C.w_pos_mem ha ⟨h, hr.2⟩).2.trans (C.profileQ_le_h h)
  have hw := (C.w_neg_mem (t := -r) ha ⟨neg_nonneg.mpr h, neg_le.mp hr.1⟩).2
  rw [neg_neg] at hw
  refine hw.trans ?_
  rw [C.h_eq_profileLine_of_le (h.trans R.profileD_pos.le), profileLine]
  have hH : 1 ≤ R.profileH := le_trans (by norm_num) C.profileChecks.1.H_bounds.1.le
  linarith only [mul_le_mul_of_nonneg_right hH (neg_le_iff_add_nonneg'.mp hr.1)]

end DirectUpperNumericCert

end DelaunayDirect
