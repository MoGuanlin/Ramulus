import DelaunayDirect.MediumAngles.TrialSupport
import DelaunayDirect.MediumAngles.FixedXSign

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r t x : ℝ}

theorem frozenS_substitute (x t p : ℝ) :
    let r := x - sin t
    frozenSExpr M.C_circ x t (k P r t) (kR M r t p) = sin t * D₀ M r t (B P r) p := by
  dsimp only
  rw [frozenSExpr, sub_eq_zero.mp (raw_cancel P (x - sin t) t), ← kT_sub_cos_mul_kR]
  ring

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem frozenS_start (hr : r ∈ Icc (T M) (F M)) :
    frozenS P (frozenX M r) (d M r) =
      sin (d M r) * D₀ M r (d M r) (B P r) (midSlope P r) := by
  rw [frozenS, H.kFrozen_eq P hr, H.frozenSlope_eq P hr]
  simpa only [frozenX, add_sub_cancel_right] using
    frozenS_substitute P (frozenX M r) (d M r) (midSlope P r)

theorem frozenS_start_free (hr : r ∈ Icc (T M) (r₁ M)) :
    frozenS P (frozenX M r) (d M r) = 0 := by
  have hm := H.free_mem_profile P hr
  rw [H.frozenS_start P (Icc_subset_Icc_right H.r₁_mem.2.le hr), B_profile P hm,
    midSlope_profile P hm.2, ← profileD₀, H.profileD₀_free P hr, mul_zero]

theorem frozenS_start_nonneg (hr : r ∈ Icc (T M) (F M)) :
    0 ≤ frozenS P (frozenX M r) (d M r) := by
  rcases le_total r (r₁ M) with h | h
  · exact (H.frozenS_start_free P ⟨hr.1, h⟩).ge
  rw [H.frozenS_start P hr, H.d_fixed h]
  exact mul_nonneg (sin_pos_of_pos_of_lt_pi (T_acute M).1
    ((T_acute M).2.trans (half_lt_self pi_pos))).le
    (D₀_nonneg_mid P ⟨(T_acute M).1, le_rfl⟩ hr)

end CrossingSigns

def frozenST (x t : ℝ) : ℝ :=
  frozenSTExpr M.C_circ x t (kFrozen P x) (frozenSlope P x)

theorem frozenSExpr_hasDerivWithinAt (C x : ℝ) {v p : ℝ → ℝ} {v' p' : ℝ} {J : Set ℝ}
    (hv : HasDerivWithinAt v v' J t) (hp : HasDerivWithinAt p p' J t) :
    HasDerivWithinAt (fun u => frozenSExpr C x u (v u) (p u))
      (frozenSTExpr C x t (v t) (p t) + cos t * v' - sin t * cos t * p') J t := by
  have hi := hasDerivWithinAt_id t J
  have hs := (hasDerivAt_sin t).hasDerivWithinAt (s := J)
  have hc := (hasDerivAt_cos t).hasDerivWithinAt (s := J)
  have h₁ := ((hs.const_sub x).sin.const_mul C).fun_sub hs
  have h₂ := ((hi.sub_const P_pi2).fun_add hv).fun_mul hc
  have h₃ := (hp.fun_mul hs).fun_mul hc
  refine ((h₁.fun_add h₂).fun_sub h₃).congr_deriv ?_
  simp only [id_eq, frozenSTExpr]
  ring

theorem frozenS_hasDerivAt (x t : ℝ) :
    HasDerivAt (frozenS P x) (frozenST P x t) t := by
  have hd := frozenSExpr_hasDerivWithinAt M.C_circ x
    (hasDerivWithinAt_const t univ (kFrozen P x)) (hasDerivWithinAt_const t univ (frozenSlope P x))
  rw [hasDerivWithinAt_univ, mul_zero, mul_zero, add_zero, sub_zero] at hd
  exact hd

theorem kR_fixedX_profile (hr : x - sin t ∈ Icc (T M) P.R_zero) :
    HasDerivAt (fun u => kR M (x - sin u) u (deriv P.V_ext (x - sin u)))
      (profileD₀R P (x - sin t) t) t := by
  rw [← hasDerivWithinAt_univ]
  have hx := ((hasDerivAt_sin t).const_sub x).hasDerivWithinAt (s := univ)
  refine (kR_hasDerivWithinAt M hx (hasDerivWithinAt_id t univ)
    (profileSlope_hasDerivAt P hr).hasDerivWithinAt (mapsTo_univ _ _)).congr_deriv ?_
  rw [id_eq, profileD₀R]
  ring

theorem sin_mul_profileD₀_fixedX_hasDerivAt (hr : x - sin t ∈ Icc (T M) P.R_zero) :
    let r := x - sin t
    HasDerivAt (fun u => sin u * profileD₀ P (x - sin u) u)
      (cos t * profileD₀ P r t + sin t * (profileD₀T P r t - cos t * profileD₀R P r t)) t := by
  have hd := profileD₀_hasDerivAt P ((hasDerivAt_sin t).const_sub x) (hasDerivAt_id' t) hr
  refine ((hasDerivAt_sin t).fun_mul hd).congr_deriv ?_
  ring

theorem frozenS_substitute_deriv (ht : t ∈ Ioo 0 P_pi2)
    (hr : x - sin t ∈ Ico (T M) P.R_zero) :
    let r := x - sin t
    frozenSTExpr M.C_circ x t (k P r t) (kR M r t (deriv P.V_ext r)) +
        cos t * profileD₀ P r t - sin t * cos t * profileD₀R P r t =
      cos t * profileD₀ P r t + sin t * (profileD₀T P r t - cos t * profileD₀R P r t) := by
  have hm := Ico_subset_Icc_self hr
  have hl := frozenSExpr_hasDerivWithinAt M.C_circ x (k_fixedX_profile_left P ht hr)
    (kR_fixedX_profile P hm).hasDerivWithinAt
  have hd := (sin_mul_profileD₀_fixedX_hasDerivAt P hm).hasDerivWithinAt (s := Iic t)
  refine (uniqueDiffWithinAt_Iic t).eq_deriv _ hl
    (hd.congr_of_eventuallyEq_of_mem ?_ self_mem_Iic)
  filter_upwards [fixedX_profile_mem_left P ht hr] with u hu
  rw [frozenS_substitute, B_profile P hu, profileD₀]

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem frozenST_start_free (hr : r ∈ Icc (T M) (r₁ M)) :
    frozenST P (frozenX M r) (d M r) = 0 := by
  have hm := Icc_subset_Icc_right H.r₁_mem.2.le hr
  have hi : frozenX M r - sin (d M r) ∈ Ico (T M) P.R_zero := by
    rw [frozenX, add_sub_cancel_right]
    exact ⟨hr.1, by linarith [hr.2, H.r₁_spec.1.2, P.hR_bounds.1]⟩
  have hd := frozenS_substitute_deriv P (raw_acute (H.d_mem hm)) hi
  obtain ⟨hR, hT⟩ := H.profileD₀_partials_free P hr
  rw [frozenST, H.kFrozen_eq P hm, H.frozenSlope_eq P hm,
    midSlope_profile P (H.free_mem_profile P hr).2]
  simpa only [frozenX, add_sub_cancel_right, H.profileD₀_free P hr, hR, hT,
    mul_zero, sub_zero, add_zero] using hd

theorem frozenS_double_contact (hr : r ∈ Icc (T M) (r₁ M)) :
    frozenS P (frozenX M r) (d M r) = 0 ∧
      HasDerivAt (frozenS P (frozenX M r)) 0 (d M r) :=
  ⟨H.frozenS_start_free P hr,
    (frozenS_hasDerivAt P _ _).congr_deriv (H.frozenST_start_free P hr)⟩

theorem frozenST_r₁ : frozenST P (r₁ M + M.a0) (T M) = 0 := by
  simpa only [frozenX, H.d_fixed le_rfl, sin_T] using
    H.frozenST_start_free P (right_mem_Icc.mpr H.r₁_mem.1.le)

end CrossingSigns

end

end DelaunayDirect.MediumAngles
