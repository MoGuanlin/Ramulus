import DelaunayDirect.MediumAngles.MiddleMinimum
import DelaunayDirect.MediumAngles.TrigBounds

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r t : ℝ}

def Q₁ (M : MatchingRootBounds) (v : ℝ) : ℝ := 1 + M.C_circ * cos v
def vCritical (M : MatchingRootBounds) : ℝ := arccos (-1 / M.C_circ)

theorem C_bounds (M : MatchingRootBounds) : 1.59 < M.C_circ ∧ M.C_circ < 1.60 :=
  ⟨lt_trans (by norm_num [C_lo15]) M.hC_lo, lt_trans M.hC_hi (by norm_num [C_hi15])⟩

theorem C_pos (M : MatchingRootBounds) : 0 < M.C_circ := by linarith [(C_bounds M).1]

theorem T_acute (M : MatchingRootBounds) : T M ∈ Ioo 0 P_pi2 :=
  ⟨by linarith [(T_bounds M).1], by linarith [T_add_a M, M.ha0_root.1]⟩

theorem F_mem (M : MatchingRootBounds) : F M ∈ Icc 0 π :=
  ⟨((T_acute M).1.trans (T_lt_F M)).le, sub_le_self _ (T_acute M).1.le⟩

theorem Q₁_strictAnti (M : MatchingRootBounds) : StrictAntiOn (Q₁ M) (Icc 0 π) :=
  fun _ hx _ hy h => add_lt_add_right (mul_lt_mul_of_pos_left (strictAntiOn_cos hx hy h)
    (C_pos M)) 1

include P in
theorem C_cos_T_gt_one : 1 < M.C_circ * cos (T M) := by
  have h := (P.hV_ext_reg.2 (T M) ⟨le_rfl, by linarith [(T_bounds M).2]⟩).1
  have he : P.V_ext (T M) = M.C_circ * cos (T M) - 1 := P.hV_ext_reg.1
  rw [he] at h
  exact sub_pos.mp h

include P in
theorem Q₁_F_neg : Q₁ M (F M) < 0 := by
  rw [Q₁, F, cos_pi_sub, mul_neg]
  linarith [C_cos_T_gt_one P]

theorem Q₁_vCritical (M : MatchingRootBounds) : Q₁ M (vCritical M) = 0 := by
  have hc := C_pos M
  have hl : -1 ≤ -1 / M.C_circ := (le_div_iff₀ hc).mpr (by linarith [(C_bounds M).1])
  have hu : -1 / M.C_circ ≤ 1 := (div_le_iff₀ hc).mpr (by linarith)
  rw [Q₁, vCritical, cos_arccos hl hu, mul_div_cancel₀ _ hc.ne', add_neg_cancel]

theorem vCritical_mem (M : MatchingRootBounds) : vCritical M ∈ Icc 0 π :=
  ⟨arccos_nonneg _, arccos_le_pi _⟩

include P in
theorem vCritical_lt_F : vCritical M < F M :=
  ((Q₁_strictAnti M).lt_iff_gt (F_mem M) (vCritical_mem M)).mp
    ((Q₁_F_neg P).trans_eq (Q₁_vCritical M).symm)

theorem C_sin_vCritical (M : MatchingRootBounds) :
    M.C_circ * sin (vCritical M) = √(M.C_circ ^ 2 - 1) := by
  have hc : M.C_circ * cos (vCritical M) = -1 := by
    have h := Q₁_vCritical M
    unfold Q₁ at h
    linarith
  have hs := sin_nonneg_of_nonneg_of_le_pi (vCritical_mem M).1 (vCritical_mem M).2
  have he : (M.C_circ * sin (vCritical M)) ^ 2 = M.C_circ ^ 2 - 1 := by
    rw [mul_pow, sin_sq, mul_sub, ← mul_pow, hc]
    ring
  rw [← he, sqrt_sq (mul_nonneg (C_pos M).le hs)]

theorem C_sin_vCritical_gt (M : MatchingRootBounds) : 1.23 < M.C_circ * sin (vCritical M) := by
  rw [C_sin_vCritical]
  apply lt_sqrt_of_sq_lt
  nlinarith [(C_bounds M).1]

theorem tail_width_gt : 0.435 < F M - P.R_zero := by
  unfold F
  linarith [pi_gt_d4, (T_bounds M).2, P.hR_bounds.2]

theorem Q₁_R_bounds : Q₁ M P.R_zero ∈ Ioo 0 0.53 := by
  have hl : 0.303 < P.R_zero - π / 2 := by linarith [pi_lt_d4, P.hR_bounds.1]
  have hu : P.R_zero - π / 2 < 0.304 := by linarith [pi_gt_d4, P.hR_bounds.2]
  obtain ⟨hs, ht⟩ := neg_cos_bounds_of_offset hl hu
  have h₁ := mul_le_mul (C_bounds M).1.le hs.le (by norm_num) (C_pos M).le
  have h₂ := mul_le_mul (C_bounds M).2.le ht.le (by linarith) (by norm_num)
  unfold Q₁
  constructor <;> linarith only [h₁, h₂]

theorem VR_pos : 0 < P.V_ext P.R_zero := by linarith [P.hVR_bounds.1]

theorem B_tail_ratio (hr : r ∈ Icc P.R_zero (F M)) :
    1 - (r - P.R_zero) / (F M - P.R_zero) ≤ B P r / P.V_ext P.R_zero := by
  have hw := sub_pos.mpr (R_mem P).2
  rw [B_tail P hr, mul_div_cancel_left₀ _ (VR_pos P).ne', ← div_pow]
  exact sub_le_sub_left (sq_le (div_nonneg (sub_nonneg.mpr hr.1) hw.le)
    ((div_le_one hw).mpr (sub_le_sub_right hr.2 _))) _

theorem Q₁_ratio_tail (ht : 0 < t) (hr : P.R_zero ≤ r) (hπ : r + t ≤ π)
    (hq : 0 < Q₁ M (r + t)) :
    0 < Q₁ M (P.R_zero + t) ∧
      Q₁ M (r + t) / Q₁ M (P.R_zero + t) ≤ B P r / P.V_ext P.R_zero := by
  have hR : π / 2 ≤ P.R_zero := by linarith [pi_lt_d4, P.hR_bounds.1]
  have h₁ := le_add_of_nonneg_right (a := P.R_zero) ht.le
  have h₂ := add_le_add_left hr t
  have ha : P.R_zero ∈ Icc 0 π := ⟨pi_div_two_pos.le.trans hR, h₁.trans (h₂.trans hπ)⟩
  have hb : P.R_zero + t ∈ Icc 0 π := ⟨ha.1.trans h₁, h₂.trans hπ⟩
  have hc : r + t ∈ Icc 0 π := ⟨hb.1.trans h₂, hπ⟩
  have hv := ((Q₁_strictAnti M).lt_iff_gt (vCritical_mem M) hc).mp
    ((Q₁_vCritical M).trans_lt hq)
  have hrF := (le_add_of_nonneg_right ht.le).trans (hv.trans (vCritical_lt_F P)).le
  have hcos := cos_drop_obtuse (hR.trans h₁) h₂ hv.le (vCritical_mem M).2
  rw [add_sub_add_right_eq_sub] at hcos
  have hd : M.C_circ * sin (vCritical M) * (r - P.R_zero) ≤
      Q₁ M (P.R_zero + t) - Q₁ M (r + t) := by
    unfold Q₁
    linarith only [mul_le_mul_of_nonneg_left hcos (C_pos M).le]
  have hp := hq.trans_le ((Q₁_strictAnti M).antitoneOn hb hc h₂)
  have he := (Q₁_strictAnti M).antitoneOn ha hb h₁
  have hs := C_sin_vCritical_gt M
  have hw := tail_width_gt P
  have hcoef : 1 / (F M - P.R_zero) ≤ M.C_circ * sin (vCritical M) / Q₁ M P.R_zero := by
    rw [div_le_div_iff₀ (sub_pos.mpr (R_mem P).2) (Q₁_R_bounds P).1]
    nlinarith only [hs, hw, (Q₁_R_bounds P).2]
  refine ⟨hp, ?_⟩
  calc
    _ = 1 - (Q₁ M (P.R_zero + t) - Q₁ M (r + t)) / Q₁ M (P.R_zero + t) := by
      rw [sub_div, div_self hp.ne', sub_sub_cancel]
    _ ≤ 1 - M.C_circ * sin (vCritical M) / Q₁ M P.R_zero * (r - P.R_zero) := by
      rw [div_mul_eq_mul_div]
      have hn := mul_nonneg (show 0 ≤ M.C_circ * sin (vCritical M) by linarith only [hs])
        (sub_nonneg.mpr hr)
      exact sub_le_sub_left ((div_le_div_of_nonneg_left hn hp he).trans
        (div_le_div_of_nonneg_right hd hp.le)) _
    _ ≤ 1 - (r - P.R_zero) / (F M - P.R_zero) := by
      have h := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hr)
      rw [div_mul_eq_mul_div, one_mul] at h
      exact sub_le_sub_left h _
    _ ≤ _ := B_tail_ratio P ⟨hr, hrF⟩

end

end DelaunayDirect.MediumAngles
