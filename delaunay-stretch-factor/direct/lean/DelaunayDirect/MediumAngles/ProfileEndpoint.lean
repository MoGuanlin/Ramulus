import DelaunayDirect.MediumAngles.ProfileArctan
import DelaunayDirect.MediumAngles.ProfileDerivative
import DelaunayDirect.MediumAngles.ProfileInitial

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set Topology

noncomputable section

theorem initialAngle_lower : 1.0692 < 2 * arctan 0.59214 := by
  rw [arctan_split_half (by norm_num)]
  have h := (abs_lt.mp (arctan_small_error
    (x := (2 * 0.59214 - 1) / (2 + 0.59214)) (by norm_num))).1
  norm_num [arctanPartial, Finset.sum_range_succ] at h ⊢
  linarith only [arctan_half_bounds.1, h]

theorem initialAngle_upper : 2 * arctan 0.59215 < 1.0693 := by
  rw [arctan_split_half (by norm_num)]
  have h := (abs_lt.mp (arctan_small_error
    (x := (2 * 0.59215 - 1) / (2 + 0.59215)) (by norm_num))).2
  norm_num [arctanPartial, Finset.sum_range_succ] at h ⊢
  linarith only [arctan_half_bounds.2, h]

theorem halfAngleSin_strictMono :
    StrictMonoOn (fun p : ℝ => 2 * p / (1 + p ^ 2)) (Ioo 0 1) := by
  intro p hp q hq hpq
  have h : p * q < 1 := (mul_lt_of_lt_one_right hp.1 hq.2).trans hp.2
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr h)]

variable (M : MatchingRootBounds)

theorem b_bounds : b M ∈ Ioo 1.0692 1.0693 := by
  have hb := angle_mem_of_tan_half_mem ⟨b_pos M, b_lt_P M⟩ (tan_half_b_bounds M)
  exact ⟨initialAngle_lower.trans hb.1, hb.2.trans initialAngle_upper⟩

theorem sin_b_bounds : sin (b M) ∈ Ioo 0.87683 0.87685 := by
  rw [sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
  have hp := (b_isProfileRoot M).mem
  obtain ⟨hl, hu⟩ := tan_half_b_bounds M
  exact ⟨lt_trans (by norm_num) (halfAngleSin_strictMono (by norm_num) hp hl),
    lt_trans (halfAngleSin_strictMono hp (by norm_num) hu) (by norm_num)⟩

theorem cos_b_bounds : cos (b M) ∈ Ioo 0.48077 0.48080 := by
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (b_pos M), b_lt_P M⟩
  rw [cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq _ (by linarith)]
  obtain ⟨hl, hu⟩ := tan_half_b_bounds M
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [pow_le_pow_left₀ (b_isProfileRoot M).mem.1.le hu.le 2]
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [pow_le_pow_left₀ (by norm_num) hl.le 2]

private theorem product_bounds {x y l u a b : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo a b)
    (hl : 0 ≤ l) (ha : 0 ≤ a) : x * y ∈ Ioo (l * a) (u * b) := by
  have hx' := hl.trans_lt hx.1
  have hy' := ha.trans_lt hy.1
  exact ⟨(mul_le_mul_of_nonneg_right hx.1.le ha).trans_lt (mul_lt_mul_of_pos_left hy.1 hx'),
    (mul_lt_mul_of_pos_right hx.2 hy').trans_le
      (mul_le_mul_of_nonneg_left hy.2.le (hx'.trans hx.2).le)⟩

theorem sin_T_add_b_bounds : sin (T M + b M) ∈ Ioo 0.94597 0.94601 := by
  rw [sin_add, sin_T]
  have h₁ := product_bounds (a0_bounds M) (cos_b_bounds M) (by norm_num) (by norm_num)
  have h₂ := product_bounds (cos_T_bounds M) (sin_b_bounds M) (by norm_num) (by norm_num)
  exact ⟨lt_trans (by norm_num) (add_lt_add h₁.1 h₂.1),
    lt_trans (add_lt_add h₁.2 h₂.2) (by norm_num)⟩

theorem cos_T_add_b_bounds : cos (T M + b M) ∈ Ioo (-0.32422) (-0.32417) := by
  rw [cos_add, sin_T]
  have h₁ := product_bounds (cos_T_bounds M) (cos_b_bounds M) (by norm_num) (by norm_num)
  have h₂ := product_bounds (a0_bounds M) (sin_b_bounds M) (by norm_num) (by norm_num)
  exact ⟨lt_trans (by norm_num) (sub_lt_sub h₁.1 h₂.2),
    lt_trans (sub_lt_sub h₁.2 h₂.1) (by norm_num)⟩

theorem initialFp_bounds {q : ℝ} (hq : q ∈ Icc 0.59214 0.59215) :
    |profileFp (Q₁ M (T M)) (M.C_circ * M.a0) (M.C_circ * cos (T M) - 1) q| < 0.00003 := by
  have h := b_isProfileRoot M
  have hm := (profileFp_strictAnti (Q₁ M (T M)) h.one_lt h.pos).antitoneOn
  have hq' : q ∈ Ioo (0 : ℝ) 1 := Icc_subset_Ioo (by norm_num) (by norm_num) hq
  have hA := Q₁_T_bounds M
  have hB := C_a0_bounds M
  have hw := initialValue_bounds M
  rw [abs_lt]
  constructor
  · refine lt_of_lt_of_le ?_ (hm hq' (by norm_num) hq.2)
    norm_num [profileFp]
    linarith only [hA.1, hB.2, hw.1]
  · refine lt_of_le_of_lt (hm (by norm_num) hq' hq.1) ?_
    norm_num [profileFp]
    linarith only [hA.2, hB.1, hw.2]

theorem initialObjective_midpoint :
    let m : ℝ := 0.592145
    let w := M.C_circ * cos (T M) - 1
    (1 + m ^ 2) * w / (2 * m) - Q₁ M (T M) * m / 2 +
      m ^ 2 * (M.C_circ * M.a0 - m) / (1 - m ^ 2) ∈ Ioo (-0.213969531145) (-0.21396953113) := by
  have hA := Q₁_T_bounds M
  have hB := C_a0_bounds M
  have hw := initialValue_bounds M
  norm_num
  constructor
  · linarith only [hA.2, hB.1, hw.1]
  · linarith only [hA.1, hB.2, hw.2]

theorem profileFpNum_div (A B w : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    profileFpNum A B w q / (2 * (q * (1 - q ^ 2)) ^ 2) = profileFp A B w q := by
  rw [profileFpNum_eq A B w hq, mul_pow, ← mul_assoc]
  have hp := hq.1
  have hz := profileZ_pos hq
  exact mul_div_cancel_left₀ _ (by positivity)

theorem initialSlope_bounds :
    odeObj M.C_circ (T M) (M.C_circ * cos (T M) - 1) (b M) ∈
      Ioo (-0.2139695313) (-0.2139695309) := by
  have hp := tan_half_b_bounds M
  have hd : |tan (b M / 2) - 0.592145| < 0.000005 := by
    rw [abs_lt]
    constructor <;> linarith only [hp.1, hp.2]
  obtain ⟨q, hq, he⟩ := odeObj_centered M.C_circ (T M) (M.C_circ * cos (T M) - 1)
    ⟨b_pos M, b_lt_P M⟩ (m := 0.592145) (by norm_num)
  have hi := uIcc_subset_Icc (by norm_num) (Ioo_subset_Icc_self hp) hq
  have hq' : q ∈ Ioo (0 : ℝ) 1 := Icc_subset_Ioo (by norm_num) (by norm_num) hi
  rw [sin_T, mul_div_assoc (_ - 0.592145), profileFpNum_div _ _ _ hq'] at he
  have herr := mul_lt_mul_of_nonneg_of_pos hd (initialFp_bounds M hi).le (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_lt] at herr
  have hm := initialObjective_midpoint M
  unfold Q₁ at hm herr
  rw [he]
  constructor <;> linarith only [hm.1, hm.2, herr.1, herr.2]

theorem V_deriv_T_bounds :
    deriv (M.V_fam M.C_circ) (T M) ∈ Ioo (-0.2139695313) (-0.2139695309) := by
  have hr := T_mem_domR M
  have hn : domR ∈ 𝓝 (T M) := Icc_mem_nhds (by linarith [(T_bounds M).1])
    (by linarith [(T_bounds M).2])
  have hv := M.hV_reg _ M.hmatch.1.1
  have he : M.V_fam M.C_circ (T M) = M.C_circ * cos (T M) - 1 := hv.1
  rw [((hv.2 _ hr).2.hasDerivAt hn).deriv,
    odeRHS_eq_of_min (M.hbeta_mem _ M.hmatch.1.1 _ hr) (M.hbeta_min _ M.hmatch.1.1 _ hr), he]
  exact initialSlope_bounds M

theorem k₀_bounds : k₀ M ∈ Ioo (-0.00043) (-0.00023) := by
  have hb := b_bounds M
  have hs := sin_b_bounds M
  have hv := product_bounds hs (initialValue_bounds M) (by norm_num) (by norm_num)
  obtain ⟨hl, hu⟩ := C_mul_mem M (by norm_num) (sin_T_add_b_bounds M)
  unfold C_lo15 at hl
  unfold C_hi15 at hu
  unfold k₀ P_pi2
  constructor
  · linarith only [pi_gt_d6, hb.2, hs.1, hu, hv.1]
  · linarith only [pi_lt_d6, hb.1, hs.2, hl, hv.2]

private theorem neg_bounds {x l u : ℝ} (hx : x ∈ Ioo (-u) (-l)) : -x ∈ Ioo l u :=
  ⟨lt_neg.mpr hx.2, neg_lt.mpr hx.1⟩

theorem k₀Slope_bounds : k₀Slope M ∈ Ioo 0.1413 0.1415 := by
  obtain ⟨hl, hu⟩ := C_mul_mem M (by norm_num) (neg_bounds (cos_T_add_b_bounds M))
  unfold C_lo15 at hl
  unfold C_hi15 at hu
  have hs := product_bounds (sin_b_bounds M) (neg_bounds (initialSlope_bounds M))
    (by norm_num) (by norm_num)
  unfold k₀Slope kR
  constructor
  · linarith only [hl, hs.2]
  · linarith only [hu, hs.1]

theorem endpointSigns : EndpointSigns M where
  value := lt_trans (k₀_bounds M).2 (by norm_num)
  slope := lt_trans (by norm_num) (k₀Slope_bounds M).1

end

end DelaunayDirect.MediumAngles
