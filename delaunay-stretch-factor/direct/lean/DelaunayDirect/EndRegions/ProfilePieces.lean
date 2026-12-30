import DelaunayDirect.NumericInterface
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology

abbrev T (M : MatchingRootBounds) := r0_of M.a0
def F (M : MatchingRootBounds) := π - T M
def bCap : ℝ := 88 / 100

lemma C_bounds (M : MatchingRootBounds) : 1.59 < M.C_circ ∧ M.C_circ < 1.5935 := by
  have hl := M.hC_lo
  have hu := M.hC_hi
  unfold C_lo15 at hl
  unfold C_hi15 at hu
  constructor <;> linarith

lemma C_pos (M : MatchingRootBounds) : 0 < M.C_circ := by linarith [(C_bounds M).1]

lemma sin_T (M : MatchingRootBounds) : sin (T M) = M.a0 :=
  (sin_pi_div_two_sub M.a0).trans M.ha0_root.2.2

lemma T_bounds (M : MatchingRootBounds) : π / 4 < T M ∧ T M < bCap := by
  unfold bCap T
  constructor <;> linarith [M.hr0_bounds, pi_lt_d4]

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x : ℝ}

lemma T_lt_R : T M < P.R_zero := by linarith [M.hr0_bounds, P.hR_bounds]
lemma half_pi_lt_R : π / 2 < P.R_zero := by linarith [P.hR_bounds, pi_lt_d4]
lemma R_lt_ext : P.R_zero < 204 / 100 := by linarith [P.hR_bounds]
lemma quad_width : 0.43 < F M - P.R_zero := by
  unfold F
  linarith [M.hr0_bounds, P.hR_bounds, pi_gt_d4]

lemma R_lt_F : P.R_zero < F M := by linarith [quad_width P]

lemma mem_ext (hx : x ∈ Icc (T M) P.R_zero) : x ∈ domExt M.a0 :=
  ⟨hx.1, hx.2.trans (R_lt_ext P).le⟩

lemma deriv_V_strictMono : StrictMonoOn (deriv P.V_ext) (domExt M.a0) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun y hy => (differentiableAt_of_deriv_ne_zero
      (P.hV_ext_convex y hy).ne').continuousAt.continuousWithinAt)
    (fun y hy => P.hV_ext_convex y (interior_subset hy))

lemma deriv_V_eq_zero_iff (hx : x ∈ domExt M.a0) :
    deriv P.V_ext x = 0 ↔ x = P.R_zero := by
  rw [← P.hR_deriv]
  exact (deriv_V_strictMono P).injOn.eq_iff hx (mem_ext P ⟨(T_lt_R P).le, le_rfl⟩)

lemma V_hasDerivAt (hx : x ∈ domExt M.a0) : HasDerivAt P.V_ext (deriv P.V_ext x) x := by
  by_cases h : x = P.R_zero
  · subst x
    exact ((P.hV_ext_reg.2 _ hx).2.hasDerivAt
      (Icc_mem_nhds (T_lt_R P) (R_lt_ext P))).differentiableAt.hasDerivAt
  exact (differentiableAt_of_deriv_ne_zero (mt (deriv_V_eq_zero_iff P hx).mp h)).hasDerivAt

def quad (x : ℝ) :=
  P.V_ext P.R_zero * (1 - (x - P.R_zero) ^ 2 / (F M - P.R_zero) ^ 2)

def curvature := 2 * P.V_ext P.R_zero / (F M - P.R_zero) ^ 2

def B (x : ℝ) :=
  if x < T M then M.C_circ * cos x - 1
  else if x ≤ P.R_zero then P.V_ext x
  else if x < F M then quad P x else 0

def G := G_of M.C_circ (B P)

def B' (x : ℝ) :=
  if x ≤ P.R_zero then deriv P.V_ext x else -curvature P * (x - P.R_zero)

def G' (x : ℝ) := M.C_circ * sin x + B' P x

lemma B_regular (hx : x ∈ Icc (T M) P.R_zero) : B P x = P.V_ext x := by
  rw [B, ite_eq_right hx.1.not_gt, ite_eq_left hx.2]

lemma B_left (hx : x ≤ T M) : B P x = M.C_circ * cos x - 1 := by
  rcases hx.eq_or_lt with rfl | h
  · exact (B_regular P ⟨le_rfl, (T_lt_R P).le⟩).trans P.hV_ext_reg.1
  exact ite_eq_left h

lemma G_left (hx : x ≤ T M) : G P x = 0 := by
  unfold G G_of
  rw [B_left P hx]
  ring

lemma B_right (hx : F M ≤ x) : B P x = 0 := by
  have h := (R_lt_F P).trans_le hx
  rw [B, ite_eq_right ((T_lt_R P).trans h).not_gt, ite_eq_right h.not_ge, ite_eq_right hx.not_gt]

lemma B_quad (hx : x ∈ Icc P.R_zero (F M)) : B P x = quad P x := by
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simp [B_regular P ⟨(T_lt_R P).le, le_rfl⟩, quad]
  rcases hx.2.eq_or_lt with hF | hF
  · subst x
    simp [B_right P le_rfl, quad, (sub_pos.mpr (R_lt_F P)).ne']
  rw [B, ite_eq_right ((T_lt_R P).trans h).not_gt, ite_eq_right h.not_ge, ite_eq_left hF]

lemma B'_quad (hx : P.R_zero ≤ x) : B' P x = -curvature P * (x - P.R_zero) := by
  rcases hx.eq_or_lt with rfl | h
  · simp [B', P.hR_deriv]
  exact ite_eq_right h.not_ge

lemma quad_hasDerivAt (x : ℝ) :
    HasDerivAt (quad P) (-curvature P * (x - P.R_zero)) x := by
  have hd := ((((hasDerivAt_id' x).sub_const P.R_zero).fun_pow 2).div_const
    ((F M - P.R_zero) ^ 2)).const_sub 1
  convert hd.const_mul (P.V_ext P.R_zero) using 1
  · rfl
  unfold curvature
  ring

lemma B_hasDerivWithinAt (hx : x ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (B P) (B' P x) (Icc (T M) (F M)) x := by
  have left (h : x ≤ P.R_zero) :
      HasDerivWithinAt (B P) (B' P x) (Icc (T M) P.R_zero) x := by
    rw [B', ite_eq_left h]
    exact (V_hasDerivAt P (mem_ext P ⟨hx.1, h⟩)).hasDerivWithinAt.congr_of_mem
      (fun _ hy => B_regular P hy) ⟨hx.1, h⟩
  have right (h : P.R_zero ≤ x) :
      HasDerivWithinAt (B P) (B' P x) (Icc P.R_zero (F M)) x := by
    rw [B'_quad P h]
    exact (quad_hasDerivAt P x).hasDerivWithinAt.congr_of_mem
      (fun _ hy => B_quad P hy) ⟨h, hx.2⟩
  rcases lt_trichotomy x P.R_zero with h | h | h
  · apply (left h.le).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Iio_mem_nhds h] with y hy hy' using ⟨hy'.1, le_of_lt hy⟩
  · rw [← Icc_union_Icc_eq_Icc (T_lt_R P).le (R_lt_F P).le]
    exact (left h.le).union (right h.ge)
  · apply (right h.le).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Ioi_mem_nhds h] with y hy hy' using ⟨le_of_lt hy, hy'.2⟩

lemma G_hasDerivWithinAt (hx : x ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (G P) (G' P x) (Icc (T M) (F M)) x := by
  have hd := ((hasDerivAt_cos x).const_mul M.C_circ).const_sub 1
  rw [mul_neg, neg_neg] at hd
  exact hd.hasDerivWithinAt.add (B_hasDerivWithinAt P hx)

lemma B_hasDerivAt_R : HasDerivAt (B P) 0 P.R_zero := by
  have h := B_hasDerivWithinAt P ⟨(T_lt_R P).le, (R_lt_F P).le⟩
  simpa [B', P.hR_deriv] using h.hasDerivAt (Icc_mem_nhds (T_lt_R P) (R_lt_F P))

lemma G_hasDerivAt_R : HasDerivAt (G P) (M.C_circ * sin P.R_zero) P.R_zero := by
  have h := G_hasDerivWithinAt P ⟨(T_lt_R P).le, (R_lt_F P).le⟩
  simpa [G', B', P.hR_deriv] using h.hasDerivAt (Icc_mem_nhds (T_lt_R P) (R_lt_F P))

lemma curvature_bounds : 0 < curvature P ∧ curvature P < 0.03 := by
  have hw := sub_pos.mpr (R_lt_F P)
  have hv : 0 < P.V_ext P.R_zero := by linarith [P.hVR_bounds]
  unfold curvature
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).2 ?_⟩
  nlinarith [quad_width P, P.hVR_bounds]

lemma B'_hasDeriv_regular (hx : x ∈ Icc (T M) P.R_zero) :
    HasDerivWithinAt (B' P) (deriv (deriv P.V_ext) x) (Icc (T M) P.R_zero) x := by
  have hd := differentiableAt_of_deriv_ne_zero (P.hV_ext_convex x (mem_ext P hx)).ne'
  exact hd.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun _ hy => ite_eq_left hy.2) hx

lemma B'_hasDeriv_quad (hx : x ∈ Icc P.R_zero (F M)) :
    HasDerivWithinAt (B' P) (-curvature P) (Icc P.R_zero (F M)) x := by
  have hd := ((hasDerivAt_id' x).sub_const P.R_zero).const_mul (-curvature P)
  rw [mul_one] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (fun _ hy => B'_quad P hy.1) hx

lemma B'_quad_bounds (hx : x ∈ Icc P.R_zero (F M)) : -0.013 < B' P x ∧ B' P x ≤ 0 := by
  have hw := sub_pos.mpr (R_lt_F P)
  have hk := (curvature_bounds P).1
  have hs : curvature P * (F M - P.R_zero) < 0.013 := by
    rw [show curvature P * (F M - P.R_zero) =
        2 * P.V_ext P.R_zero / (F M - P.R_zero) by unfold curvature; field_simp]
    exact (div_lt_iff₀ hw).2 (by linarith [quad_width P, P.hVR_bounds])
  rw [B'_quad P hx.1, neg_mul]
  have hxw : x - P.R_zero ≤ F M - P.R_zero := sub_le_sub hx.2 le_rfl
  exact ⟨neg_lt_neg ((mul_le_mul_of_nonneg_left hxw hk.le).trans_lt hs),
    neg_nonpos.mpr (mul_nonneg hk.le (sub_nonneg.mpr hx.1))⟩

lemma B'_bounds (hx : x ∈ Icc (T M) (F M)) : -0.22 < B' P x ∧ B' P x ≤ 0 := by
  rcases le_total x P.R_zero with h | h
  · have he := mem_ext P ⟨hx.1, h⟩
    rw [B', ite_eq_left h]
    refine ⟨by linarith [(abs_lt.mp (P.hV_ext_deriv_bound x he)).1], ?_⟩
    exact ((deriv_V_strictMono P).monotoneOn he
      (mem_ext P ⟨(T_lt_R P).le, le_rfl⟩) h).trans_eq P.hR_deriv
  have hb := B'_quad_bounds P ⟨h, hx.2⟩
  exact ⟨by linarith [hb.1], hb.2⟩

lemma G'_bounds (hx : x ∈ Icc (T M) (F M)) : 0.95 < G' P x ∧ G' P x < 1.6 := by
  unfold G'
  rcases le_total x P.R_zero with h | h
  · rw [B', ite_eq_left h]
    constructor <;> linarith [P.hG_deriv_bounds x (mem_ext P ⟨hx.1, h⟩)]
  have hs : M.a0 ≤ sin x := by
    rw [← sin_T M, ← sin_pi_sub x]
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith [pi_pos, M.hr0_bounds]
    · linarith [half_pi_lt_R P]
    · have hu : x ≤ π - T M := hx.2
      linarith
  have hb := B'_quad_bounds P ⟨h, hx.2⟩
  constructor
  · nlinarith [(C_bounds M).1, M.ha0_root.1, hb.1]
  · linarith [(C_bounds M).2, hb.2, mul_le_mul_of_nonneg_left (sin_le_one x) (C_pos M).le]

end DelaunayDirect.EndRegions
