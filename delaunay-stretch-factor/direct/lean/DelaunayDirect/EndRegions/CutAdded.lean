import DelaunayDirect.EndRegions.CutImmediate
import DelaunayDirect.EndRegions.ImmediateSupport

noncomputable section
namespace DelaunayDirect.EndRegions.Cut

open DirectModel Real Set

variable {M : MatchingRootBounds} {φ z q : ℝ}

lemma sin_gain (M : MatchingRootBounds) (hq : q ∈ Icc 0 (π - 2.1)) :
    0.28 * q ≤ M.C_circ * sin q - q := by
  have hπ := pow_le_pow_left₀ (hq.1.trans hq.2)
    (show π - 2.1 ≤ 1.042 by linarith [pi_lt_d4]) 2
  have hc : 0.28 < M.C_circ * (1 - (π - 2.1) ^ 2 / 6) - 1 := by
    linarith only [(C_bounds M).1, mul_le_mul_of_nonneg_left hπ (C_pos M).le]
  have hs : (1 - (π - 2.1) ^ 2 / 6) * q ≤ sin q := by
    refine le_trans ?_ (sin_ge_sub_cube hq.1)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.1 hq.2 2) hq.1]
  linarith only [mul_le_mul_of_nonneg_right hc.le hq.1,
    mul_le_mul_of_nonneg_left hs (C_pos M).le]

variable (P : ProfileBounds M)

lemma profile_factors :
    2 * sin (T M) * 0.074 / (F M - P.R_zero) < 0.26 ∧
    4 * sin (T M) * P.V_ext P.R_zero / (F M - P.R_zero) < 0.26 := by
  have hw := sub_pos.mpr (R_lt_F P)
  have hs := sin_pos_on_cap (T_mem_cap M)
  have ha : sin (T M) < 75 / 100 := by rw [sin_T]; exact M.ha0_root.2.1
  rw [div_lt_iff₀ hw, div_lt_iff₀ hw]
  constructor
  · linarith only [ha, quad_width P]
  linarith only [ha, quad_width P, mul_le_mul_of_nonneg_left P.hVR_bounds.2.le hs.le]

lemma quad_correction (hφ : φ ∈ Icc P.R_zero (F M)) :
    2 * sin (T M) * B P φ ≤
      4 * sin (T M) * P.V_ext P.R_zero / (F M - P.R_zero) * (F M - φ) := by
  have hw := sub_pos.mpr (R_lt_F P)
  have hs := sin_pos_on_cap (T_mem_cap M)
  have hv : 0 < P.V_ext P.R_zero := by linarith [P.hVR_bounds.1]
  rw [B_quad P hφ, quad]
  calc
    _ ≤ 2 * sin (T M) * (P.V_ext P.R_zero * (2 * (F M - φ) / (F M - P.R_zero))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hv.le
      field_simp
      linarith only [sq_nonneg (F M - φ)]
    _ = _ := by ring

lemma profile_correction (hφ : φ ∈ Icc (T M) (F M)) :
    2 * sin (T M) * B P φ ≤ 0.26 * (F M - φ) := by
  obtain ⟨hl, hr⟩ := profile_factors P
  rcases le_total φ P.R_zero with h | h
  · have hs := sin_pos_on_cap (T_mem_cap M)
    calc
      _ ≤ 2 * sin (T M) * 0.074 :=
        mul_le_mul_of_nonneg_left (B_bounds P hφ).2.le (by positivity)
      _ ≤ 0.26 * (F M - P.R_zero) := ((div_lt_iff₀ (sub_pos.mpr (R_lt_F P))).mp hl).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by norm_num)
  exact (quad_correction P ⟨h, hφ.2⟩).trans
    (mul_le_mul_of_nonneg_right hr.le (sub_nonneg.mpr hφ.2))

lemma added_eval (hα : φ + z * sin (T M) = P_pi2) :
    convertReward M φ z (T M) (A₁ P φ z) =
      (F M - φ) - M.C_circ * sin (F M - φ) + 2 * sin (T M) * B P φ := by
  rw [A₁, ← addedSupport_eval, hα, addedSupport,
    show (φ + T M - (φ - T M)) / 2 = T M by ring,
    show (φ - T M + (φ + T M)) / 2 = φ by ring,
    show F M - φ = π - (φ + T M) by unfold F; ring, sin_pi_sub, P_pi2]
  ring

theorem added_price (hz : z ∈ Icc (-1) 1) (hα : φ + z * sin (T M) = P_pi2)
    (hm : 1 ≤ m P φ (T M)) :
    convertReward M φ z (T M) (A₁ P φ z) ≤ -0.02 * (F M - φ) := by
  have hφ := phi_mem hz hα
  have hv := (added_location P (T_mem_cap M) hm).2
  have hq : F M - φ ∈ Icc 0 (π - 2.1) :=
    ⟨sub_nonneg.mpr hφ.2, by unfold F; linarith only [hv]⟩
  rw [added_eval P hα]
  linarith only [sin_gain M hq, profile_correction P hφ]

end DelaunayDirect.EndRegions.Cut
