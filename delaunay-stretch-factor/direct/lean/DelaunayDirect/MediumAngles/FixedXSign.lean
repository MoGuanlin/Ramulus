import DelaunayDirect.MediumAngles.FrozenDerivative
import DelaunayDirect.MediumAngles.TailEstimate

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {r t : ℝ}

theorem end_acute (ht : t ∈ Ioc 0 (T M)) : t ∈ Ioo 0 P_pi2 :=
  ⟨ht.1, ht.2.trans_lt (T_acute M).2⟩

theorem B_cos (hr : r ≤ T M) : B P r = M.C_circ * cos r - 1 := by
  rcases hr.eq_or_lt with rfl | h
  · rw [B_profile P (left_mem_Icc.mpr (R_mem P).1.le)]
    exact P.hV_ext_reg.1
  exact ite_eq_left h

theorem B_zero (hr : F M ≤ r) : B P r = 0 := by
  have h := (R_mem P).2.trans_le hr
  simp [B, ((R_mem P).1.trans h).not_gt, h.not_ge, hr.not_gt]

theorem B_cos_hasDerivWithinAt (hr : r ≤ T M) :
    HasDerivWithinAt (B P) (-M.C_circ * sin r) (Iic (T M)) r := by
  have hd := ((hasDerivAt_cos r).const_mul M.C_circ).sub_const 1
  rw [mul_neg, ← neg_mul] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (fun _ => B_cos P) hr

theorem B_zero_hasDerivWithinAt (hr : F M ≤ r) :
    HasDerivWithinAt (B P) 0 (Ici (F M)) r :=
  (hasDerivWithinAt_const _ _ _).congr_of_mem (fun _ => B_zero P) hr

theorem D₀_cos (hr : r ≤ T M) (t : ℝ) :
    D₀ M r t (B P r) (-M.C_circ * sin r) =
      (1 + cos t) * (M.C_circ * cos (r - t) - 1) := by
  rw [D₀, B_cos P hr, cos_add, cos_sub]
  ring

theorem D₀_nonneg_cos (ht : t ∈ Ioc 0 (T M)) (hr : r ∈ Icc t (T M)) :
    0 ≤ D₀ M r t (B P r) (-M.C_circ * sin r) := by
  rw [D₀_cos P hr.2]
  have hcos := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hr.1)
    ((T_acute M).2.trans (half_lt_self pi_pos)).le ((sub_le_self _ ht.1.le).trans hr.2)
  exact mul_nonneg (by linarith [neg_one_le_cos t]) (sub_nonneg.mpr
    ((C_cos_T_gt_one P).le.trans (mul_le_mul_of_nonneg_left hcos (C_pos M).le)))

theorem D₀_nonneg_zero (ht : t ∈ Ioc 0 (T M)) (hr : r ∈ Icc (F M) (π - t)) :
    0 ≤ D₀ M r t (B P r) 0 := by
  have hp := hr.1.trans (le_add_of_nonneg_right ht.1.le)
  have hq := (Q₁_strictAnti M).antitoneOn (F_mem M)
    ⟨(F_mem M).1.trans hp, le_sub_iff_add_le.mp hr.2⟩ hp
  rw [D₀, B_zero P hr.1, mul_zero, sub_zero, mul_zero, sub_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cos_le_one t))
    (hq.trans (Q₁_F_neg P).le)

theorem B_tail_nonneg (hr : r ∈ Icc P.R_zero (F M)) : 0 ≤ B P r := by
  have h := (div_le_one (sub_pos.mpr (R_mem P).2)).mpr (sub_le_sub_right hr.2 P.R_zero)
  have hp := (le_div_iff₀ (VR_pos P)).mp ((sub_nonneg.mpr h).trans (B_tail_ratio P hr))
  rwa [zero_mul] at hp

theorem midSlope_tail_nonpos (hr : P.R_zero ≤ r) : midSlope P r ≤ 0 := by
  rw [midSlope_tail P hr, tailCurvature]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (VR_pos P).le) (sq_nonneg _)) (sub_nonneg.mpr hr)

theorem D₀_nonneg_tail (ht : t ∈ Ioc 0 (T M)) (hr : r ∈ Icc P.R_zero (F M)) :
    0 ≤ D₀ M r t (B P r) (midSlope P r) := by
  have ha := end_acute ht
  have hs := sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans (half_lt_self pi_pos))
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ha.1, ha.2⟩
  have h₁ := sub_nonneg.mpr (cos_le_one t)
  have h₂ : 0 ≤ 2 * cos t := by positivity
  have hB := B_tail_nonneg P hr
  have hB' := mul_nonpos_of_nonneg_of_nonpos hs.le (midSlope_tail_nonpos P hr.1)
  rw [D₀, sub_nonneg]
  refine le_trans (b := 2 * cos t * B P r) ?_
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hB')) h₂)
  rcases le_or_gt (Q₁ M (r + t)) 0 with hq | hq
  · exact (mul_nonpos_of_nonneg_of_nonpos h₁ hq).trans (mul_nonneg h₂ hB)
  have hπ : r + t ≤ π := by unfold F at hr; linarith [hr.2, ht.2]
  obtain ⟨hp, he⟩ := Q₁_ratio_tail P ht.1 hr.1 hπ hq
  have hR := right_mem_Icc.mpr (R_mem P).1.le
  have hd := D₀_nonneg_profile P hR ha
  rw [D₀, B_profile P hR, P.hR_deriv, mul_zero, sub_zero, sub_nonneg] at hd
  calc
    _ ≤ (1 - cos t) * (B P r / P.V_ext P.R_zero * Q₁ M (P.R_zero + t)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp he) h₁
    _ = B P r / P.V_ext P.R_zero * ((1 - cos t) * Q₁ M (P.R_zero + t)) := mul_left_comm ..
    _ ≤ B P r / P.V_ext P.R_zero * (2 * cos t * P.V_ext P.R_zero) :=
      mul_le_mul_of_nonneg_left hd (div_nonneg hB (VR_pos P).le)
    _ = _ := by rw [mul_left_comm, div_mul_cancel₀ _ (VR_pos P).ne']

theorem D₀_nonneg_mid (ht : t ∈ Ioc 0 (T M)) (hr : r ∈ Icc (T M) (F M)) :
    0 ≤ D₀ M r t (B P r) (midSlope P r) := by
  rcases le_total r P.R_zero with h | h
  · rw [midSlope_profile P h]
    exact D₀_nonneg_profile P ⟨hr.1, h⟩ (end_acute ht)
  exact D₀_nonneg_tail P ht ⟨h, hr.2⟩

theorem D₀_nonneg_end (ht : t ∈ Ioc 0 (T M)) (hr : r ∈ Icc t (π - t)) :
    (r ≤ T M → 0 ≤ D₀ M r t (B P r) (-M.C_circ * sin r)) ∧
    (r ∈ Icc (T M) P.R_zero → 0 ≤ D₀ M r t (B P r) (deriv P.V_ext r)) ∧
    (r ∈ Icc P.R_zero (F M) → 0 ≤ D₀ M r t (B P r) (tailCurvature P * (r - P.R_zero))) ∧
    (F M ≤ r → 0 ≤ D₀ M r t (B P r) 0) := by
  refine ⟨fun h => D₀_nonneg_cos P ht ⟨hr.1, h⟩,
    fun h => D₀_nonneg_profile P h (end_acute ht), ?_, fun h => D₀_nonneg_zero P ht ⟨h, hr.2⟩⟩
  intro h
  rw [← midSlope_tail P h.1]
  exact D₀_nonneg_tail P ht h

end

end DelaunayDirect.MediumAngles
