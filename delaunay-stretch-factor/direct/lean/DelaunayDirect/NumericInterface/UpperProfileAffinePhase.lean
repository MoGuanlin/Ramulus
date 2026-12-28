module

public import DelaunayDirect.NumericInterface.UpperProfileMatch
public import DelaunayDirect.NumericInterface.UpperProfilePolynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.ODERootData

open Real Set ProfileMatch

variable (R : ODERootData) {δ b t q : ℝ}

def profileAffineBeta : ℝ := 0.49

def profileAffineWidth : ℝ := R.profileEnd - 1.4

def profileAffineB (δ : ℝ) : ℝ := R.profileEnd - δ

def profileAffineZ (δ : ℝ) : ℝ := -R.D + profileAffineBeta * δ

theorem profileAffineWidth_pos : 0 < R.profileAffineWidth :=
  sub_pos.mpr (R.profile_angle_bounds.2.2.1.trans R.profileEnd_mem.1)

theorem profileAffine_range :
    0 < profileAffineBeta * R.profileAffineWidth ∧
      profileAffineBeta * R.profileAffineWidth < R.p + R.D := by
  refine ⟨mul_pos (by norm_num [profileAffineBeta]) R.profileAffineWidth_pos, ?_⟩
  unfold profileAffineBeta profileAffineWidth profileEnd
  linarith only [pi_lt_d2, R.D_bracket.1, abs_le.mp R.box.2.2.1]

theorem profileAffineB_zero : R.profileAffineB 0 = R.profileEnd := sub_zero _

theorem profileAffineB_sub (b : ℝ) : R.profileAffineB (R.profileEnd - b) = b :=
  sub_sub_cancel _ _

theorem profileAffineB_mem_iff :
    R.profileAffineB δ ∈ Icc 1.4 R.profileEnd ↔ δ ∈ Icc 0 R.profileAffineWidth := by
  rw [profileAffineB, profileAffineWidth, mem_Icc, mem_Icc, sub_le_self_iff, le_sub_comm, and_comm]

theorem profileAffineOffset_mem (hb : b ∈ Icc 1.4 R.profileEnd) :
    R.profileEnd - b ∈ Icc 0 R.profileAffineWidth := by
  rwa [← R.profileAffineB_mem_iff, R.profileAffineB_sub]

theorem profileAffineB_mem_reduced (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    R.profileAffineB δ ∈ Ioc 0 R.profileEnd := by
  obtain ⟨hl, hu⟩ := R.profileAffineB_mem_iff.mpr hδ
  exact ⟨lt_of_lt_of_le (by norm_num) hl, hu⟩

theorem profileAffineB_interior (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    R.profileAffineB δ ∈ Ioo 0 π :=
  R.profileMatch_subset (R.profileAffineB_mem_reduced hδ)

theorem profileAffineZ_zero : R.profileAffineZ 0 = -R.D := by simp [profileAffineZ]

theorem hasDerivAt_profileAffineB (δ : ℝ) : HasDerivAt R.profileAffineB (-1) δ :=
  (hasDerivAt_id' δ).const_sub R.profileEnd

theorem hasDerivAt_profileAffineZ (δ : ℝ) : HasDerivAt R.profileAffineZ profileAffineBeta δ :=
  (((hasDerivAt_id' δ).const_mul profileAffineBeta).const_add (-R.D)).congr_deriv (mul_one _)

theorem profileAffineZ_image :
    R.profileAffineZ '' Icc 0 R.profileAffineWidth =
      Icc (-R.D) (-R.D + profileAffineBeta * R.profileAffineWidth) := by
  have hc : Continuous R.profileAffineZ :=
    continuous_iff_continuousAt.mpr fun x => (R.hasDerivAt_profileAffineZ x).continuousAt
  have hm : Monotone R.profileAffineZ := fun _ _ h =>
    add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num [profileAffineBeta])) _
  rw [hc.continuousOn.image_Icc_of_monotoneOn R.profileAffineWidth_pos.le (hm.monotoneOn _),
    R.profileAffineZ_zero]
  rfl

theorem profileAffineZ_mem (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    R.profileAffineZ δ ∈ Ico (-R.D) R.p := by
  have hz := mem_image_of_mem R.profileAffineZ hδ
  rw [R.profileAffineZ_image] at hz
  exact ⟨hz.1, hz.2.trans_lt (by linarith only [R.profileAffine_range.2])⟩

def profileAffineArg (δ : ℝ) : ℝ := L (R.profileAffineB δ) + R.profileAffineZ δ

def profileAffineDelta (δ : ℝ) : ℝ := R.U_star * sin (R.profileAffineArg δ) - R.profileH

def profileAffineF (δ t : ℝ) : ℝ :=
  (1 + t) * R.profileAffineDelta δ + (R.profileD - t) ^ 2 * R.profileP t -
    k (R.profileAffineB δ) * R.g (R.profileAffineZ δ)

def profileAffineC (δ : ℝ) : ℝ := R.profileAffineF δ R.profileD

theorem profileAffineC_eq (δ : ℝ) :
    R.profileAffineC δ = (1 + R.profileD) * R.profileAffineDelta δ -
      k (R.profileAffineB δ) * R.g (R.profileAffineZ δ) := by
  simp [profileAffineC, profileAffineF]

theorem profileAffineF_eq_C (δ t : ℝ) :
    R.profileAffineF δ t = R.profileAffineC δ - (R.profileD - t) * R.profileAffineDelta δ +
      (R.profileD - t) ^ 2 * R.profileP t := by
  rw [R.profileAffineC_eq, profileAffineF]
  ring

def profileAffineDeltaSlope (δ : ℝ) : ℝ :=
  R.U_star * cos (R.profileAffineArg δ) * (profileAffineBeta - LSlope (R.profileAffineB δ))

def profileAffineDeltaSecond (δ : ℝ) : ℝ :=
  R.U_star * (cos (R.profileAffineArg δ) * LSecond (R.profileAffineB δ) -
    sin (R.profileAffineArg δ) * (profileAffineBeta - LSlope (R.profileAffineB δ)) ^ 2)

def profileAffineFSlope (δ t : ℝ) : ℝ :=
  (1 + t) * R.profileAffineDeltaSlope δ +
    kSlope (R.profileAffineB δ) * R.g (R.profileAffineZ δ) -
    k (R.profileAffineB δ) * profileAffineBeta * R.gSlope (R.profileAffineZ δ)

def profileAffineCSlope (δ : ℝ) : ℝ := R.profileAffineFSlope δ R.profileD

def profileAffineCSecond (δ : ℝ) : ℝ :=
  (1 + R.profileD) * R.profileAffineDeltaSecond δ -
    kSecond (R.profileAffineB δ) * R.g (R.profileAffineZ δ) +
    2 * kSlope (R.profileAffineB δ) * profileAffineBeta * R.gSlope (R.profileAffineZ δ) -
    k (R.profileAffineB δ) * profileAffineBeta ^ 2 * R.gSecond (R.profileAffineZ δ)

theorem hasDerivAt_profileAffineArg (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    HasDerivAt R.profileAffineArg (profileAffineBeta - LSlope (R.profileAffineB δ)) δ := by
  have hl := (hasDerivAt_L (R.profileAffineB_interior hδ)).comp δ (R.hasDerivAt_profileAffineB δ)
  exact (hl.fun_add (R.hasDerivAt_profileAffineZ δ)).congr_deriv (by ring)

theorem hasDerivAt_profileAffineDelta (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    HasDerivAt R.profileAffineDelta (R.profileAffineDeltaSlope δ) δ := by
  refine (((R.hasDerivAt_profileAffineArg hδ).sin.const_mul R.U_star).sub_const
    R.profileH).congr_deriv ?_
  rw [profileAffineDeltaSlope, mul_assoc]

theorem hasDerivAt_profileAffineDeltaSlope (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    HasDerivAt R.profileAffineDeltaSlope (R.profileAffineDeltaSecond δ) δ := by
  have hc := (R.hasDerivAt_profileAffineArg hδ).cos.const_mul R.U_star
  have hl := (hasDerivAt_LSlope (R.profileAffineB_interior hδ)).comp δ
    (R.hasDerivAt_profileAffineB δ)
  refine (hc.fun_mul (hl.const_sub profileAffineBeta)).congr_deriv ?_
  simp only [Function.comp_apply, profileAffineDeltaSecond]
  ring

theorem hasDerivAt_profileAffineF (hδ : δ ∈ Icc 0 R.profileAffineWidth) (t : ℝ) :
    HasDerivAt (fun x => R.profileAffineF x t) (R.profileAffineFSlope δ t) δ := by
  have hd := ((R.hasDerivAt_profileAffineDelta hδ).const_mul (1 + t)).add_const
    ((R.profileD - t) ^ 2 * R.profileP t)
  have hk := (hasDerivAt_k (R.profileAffineB_interior hδ)).comp δ (R.hasDerivAt_profileAffineB δ)
  have hg := (R.hasDerivAt_g (mem_Icc_of_Ico (R.profileAffineZ_mem hδ))).comp δ
    (R.hasDerivAt_profileAffineZ δ)
  refine (hd.fun_sub (hk.fun_mul hg)).congr_deriv ?_
  simp only [Function.comp_apply, profileAffineFSlope]
  ring

theorem hasDerivAt_profileAffineC (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    HasDerivAt R.profileAffineC (R.profileAffineCSlope δ) δ :=
  R.hasDerivAt_profileAffineF hδ R.profileD

theorem hasDerivAt_profileAffineCSlope (hδ : δ ∈ Icc 0 R.profileAffineWidth) :
    HasDerivAt R.profileAffineCSlope (R.profileAffineCSecond δ) δ := by
  have hb := R.profileAffineB_interior hδ
  have hz := mem_Icc_of_Ico (R.profileAffineZ_mem hδ)
  have hd := (R.hasDerivAt_profileAffineDeltaSlope hδ).const_mul (1 + R.profileD)
  have hk := (hasDerivAt_k hb).comp δ (R.hasDerivAt_profileAffineB δ)
  have hk' := (hasDerivAt_kSlope hb).comp δ (R.hasDerivAt_profileAffineB δ)
  have hg := (R.hasDerivAt_g hz).comp δ (R.hasDerivAt_profileAffineZ δ)
  have hg' := (R.hasDerivAt_gSlope hz).comp δ (R.hasDerivAt_profileAffineZ δ)
  refine ((hd.fun_add (hk'.fun_mul hg)).fun_sub
    ((hk.mul_const profileAffineBeta).fun_mul hg')).congr_deriv ?_
  simp only [Function.comp_apply, profileAffineCSecond, gSecond]
  ring

theorem profileAffineArg_zero : R.profileAffineArg 0 = R.D := by
  rw [profileAffineArg, R.profileAffineB_zero, R.profileEnd_data.1, R.profileAffineZ_zero]
  ring

theorem profileAffineDelta_zero : R.profileAffineDelta 0 = 0 := by
  rw [profileAffineDelta, R.profileAffineArg_zero, profileH, sub_self]

theorem profileAffineDeltaSlope_zero :
    R.profileAffineDeltaSlope 0 = R.U_star * R.D * profileAffineBeta := by
  rw [profileAffineDeltaSlope, R.profileAffineArg_zero, R.cos_D, R.profileAffineB_zero,
    R.profileEnd_data.2.2.2, sub_zero]

theorem profileAffineC_zero : R.profileAffineC 0 = 0 := by
  rw [R.profileAffineC_eq, R.profileAffineDelta_zero, R.profileAffineZ_zero, R.g_initial,
    mul_zero, mul_zero, sub_self]

theorem profileAffineCSlope_zero : R.profileAffineCSlope 0 = 0 := by
  rw [profileAffineCSlope, profileAffineFSlope, R.profileAffineDeltaSlope_zero,
    R.profileAffineB_zero, R.profileEnd_data.2.1, R.profileAffineZ_zero, R.g_initial,
    R.gSlope_initial]
  ring

theorem profileAffineF_zero (t : ℝ) :
    R.profileAffineF 0 t = (R.profileD - t) ^ 2 * R.profileP t := by
  rw [R.profileAffineF_eq_C, R.profileAffineC_zero, R.profileAffineDelta_zero, mul_zero,
    sub_zero, zero_add]

theorem profileAffineF_zero_nonneg (ht : 0 ≤ t) : 0 ≤ R.profileAffineF 0 t := by
  rw [R.profileAffineF_zero]
  exact mul_nonneg (sq_nonneg _) (R.profileP_pos ht).le

theorem profileAffineF_zero_eq_zero_iff (ht : 0 ≤ t) :
    R.profileAffineF 0 t = 0 ↔ t = R.profileD := by
  rw [R.profileAffineF_zero, mul_eq_zero, or_iff_left (R.profileP_pos ht).ne',
    sq_eq_zero_iff, sub_eq_zero, eq_comm]

def profileCornerLHS (b v z : ℝ) : ℝ :=
  R.U_star * (1 - v) * sin (L b + z) - k b * R.combinedG z

theorem profileCornerLHS_affine_sub_line (hδ : δ ∈ Icc 0 R.profileAffineWidth) (t : ℝ) :
    R.profileCornerLHS (R.profileAffineB δ) (-t) (R.profileAffineZ δ) - (1 + R.profileLine t) =
      (1 + t) * R.profileAffineDelta δ - k (R.profileAffineB δ) * R.g (R.profileAffineZ δ) := by
  rw [profileCornerLHS, R.combinedG_eq_g (mem_Icc_of_Ico (R.profileAffineZ_mem hδ)),
    profileLine, profileAffineDelta, profileAffineArg]
  ring

theorem profileAffineF_eq_residual (hδ : δ ∈ Icc 0 R.profileAffineWidth) (t : ℝ) :
    R.profileAffineF δ t =
      R.profileCornerLHS (R.profileAffineB δ) (-t) (R.profileAffineZ δ) -
        (1 + R.profilePoly t) := by
  rw [profileAffineF, profilePoly]
  linarith only [R.profileCornerLHS_affine_sub_line hδ t]

theorem profileAffineC_le_residual (hδ : δ ∈ Icc 0 R.profileAffineWidth)
    (hΔ : 0 ≤ R.profileAffineDelta δ) (ht : R.profileD ≤ t) (hq : q ≤ R.profileLine t) :
    R.profileAffineC δ ≤
      R.profileCornerLHS (R.profileAffineB δ) (-t) (R.profileAffineZ δ) - (1 + q) := by
  rw [R.profileAffineC_eq]
  calc
    _ ≤ (1 + t) * R.profileAffineDelta δ - k (R.profileAffineB δ) * R.g (R.profileAffineZ δ) :=
      sub_le_sub (mul_le_mul_of_nonneg_right (add_le_add_right ht _) hΔ) le_rfl
    _ = _ := (R.profileCornerLHS_affine_sub_line hδ t).symm
    _ ≤ _ := sub_le_sub_left (add_le_add_right hq _) _

theorem profileCornerLHS_of_affine (hb : b ∈ Icc 1.4 R.profileEnd) (ht : 0 ≤ t)
    (hpoly : t ≤ R.profileD → q = R.profilePoly t)
    (hline : R.profileD ≤ t → q ≤ R.profileLine t)
    (hΔ : 0 ≤ R.profileAffineDelta (R.profileEnd - b))
    (hF : ∀ s ∈ Icc 0 R.profileD, 0 ≤ R.profileAffineF (R.profileEnd - b) s) :
    1 + q ≤ R.profileCornerLHS b (-t) (R.profileAffineZ (R.profileEnd - b)) := by
  have hδ := R.profileAffineOffset_mem hb
  rcases le_total t R.profileD with h | h
  · have hf := hF t ⟨ht, h⟩
    rwa [R.profileAffineF_eq_residual hδ, R.profileAffineB_sub, sub_nonneg, ← hpoly h] at hf
  · have hc : 0 ≤ R.profileAffineC (R.profileEnd - b) :=
      hF R.profileD (right_mem_Icc.mpr R.profileD_pos.le)
    have hr := hc.trans (R.profileAffineC_le_residual hδ hΔ h (hline h))
    rwa [R.profileAffineB_sub, sub_nonneg] at hr

end DelaunayDirect.ODERootData
