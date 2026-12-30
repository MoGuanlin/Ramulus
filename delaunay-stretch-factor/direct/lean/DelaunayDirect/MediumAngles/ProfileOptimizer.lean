import DelaunayDirect.MediumAngles.ProfileScalar
import DelaunayDirect.MediumAngles.TailEstimate

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {j p r : ℝ}

theorem tan_half_strictMono : StrictMonoOn (fun t => tan (t / 2)) (Ioo 0 P_pi2) := by
  intro x hx y hy hxy
  exact tan_lt_tan_of_nonneg_of_lt_pi_div_two (half_pos hx.1).le
    ((half_lt_self hy.1).trans hy.2) (div_lt_div_of_pos_right hxy two_pos)

theorem tan_half_mem (hj : j ∈ Ioo 0 P_pi2) : tan (j / 2) ∈ Ioo (0 : ℝ) 1 := by
  have hu : j / 2 < π / 4 := by unfold P_pi2 at hj; linarith [hj.2]
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two (half_pos hj.1) ((half_lt_self hj.1).trans hj.2), ?_⟩
  rw [← tan_pi_div_four]
  exact tan_lt_tan_of_nonneg_of_lt_pi_div_two (half_pos hj.1).le (by linarith [pi_pos]) hu

theorem two_arctan_mem (hp : p ∈ Ioo (0 : ℝ) 1) : 2 * arctan p ∈ Ioo 0 P_pi2 := by
  have hu := arctan_strictMono hp.2
  rw [arctan_one] at hu
  exact ⟨mul_pos two_pos (arctan_pos.mpr hp.1), by unfold P_pi2; linarith⟩

theorem angle_mem_of_tan_half_mem {l u : ℝ} (hj : j ∈ Ioo 0 P_pi2)
    (hp : tan (j / 2) ∈ Ioo l u) : j ∈ Ioo (2 * arctan l) (2 * arctan u) := by
  have he := arctan_tan ((neg_lt_zero.mpr pi_div_two_pos).trans (half_pos hj.1))
    ((half_lt_self hj.1).trans hj.2)
  have hl := arctan_strictMono hp.1
  have hu := arctan_strictMono hp.2
  rw [he] at hl hu
  constructor <;> linarith

theorem odeObj_eq_neg_profileF (c r w : ℝ) (hj : j ∈ Ioo 0 P_pi2) :
    odeObj c r w j = -profileF (1 + c * cos r) (c * sin r) w (tan (j / 2)) := by
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hj.1, hj.2⟩
  have hp := tan_half_mem hj
  rw [odeObj, cos_add, sin_eq_two_mul_tan_half_div_one_add_tan_half_sq j,
    cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq j (by linarith), profileF]
  field_simp [hp.1.ne', (profileZ_pos hp).ne']
  ring

theorem odeObj_centered (c r w : ℝ) (hj : j ∈ Ioo 0 P_pi2) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    let A := 1 + c * cos r
    let B := c * sin r
    let p := tan (j / 2)
    ∃ q ∈ uIcc m p, odeObj c r w j =
      (1 + m ^ 2) * w / (2 * m) - A * m / 2 + m ^ 2 * (B - m) / (1 - m ^ 2) -
        (p - m) * profileFpNum A B w q / (2 * (q * (1 - q ^ 2)) ^ 2) := by
  obtain ⟨q, hq, he⟩ := profileF_sub (1 + c * cos r) (c * sin r) w hm (tan_half_mem hj)
  refine ⟨q, hq, ?_⟩
  rw [odeObj_eq_neg_profileF _ _ _ hj, ← he]
  unfold profileF
  ring

theorem profileFp_zero_of_min {c r w : ℝ} (hj : j ∈ Ioo 0 P_pi2)
    (hm : ∀ t ∈ Ioo 0 P_pi2, odeObj c r w j ≤ odeObj c r w t) :
    profileFp (1 + c * cos r) (c * sin r) w (tan (j / 2)) = 0 := by
  have hp := tan_half_mem hj
  have hmax : IsMaxOn (profileF (1 + c * cos r) (c * sin r) w) (Ioo 0 1) (tan (j / 2)) := by
    intro q hq
    have ht := two_arctan_mem hq
    have h := hm _ ht
    rw [odeObj_eq_neg_profileF _ _ _ hj, odeObj_eq_neg_profileF _ _ _ ht,
      show 2 * arctan q / 2 = arctan q by ring, tan_arctan, neg_le_neg_iff] at h
    exact h
  exact (hmax.isLocalMax (Ioo_mem_nhds hp.1 hp.2)).hasDerivAt_eq_zero
    (profileF_hasDerivAt _ _ _ hp)

variable (M : MatchingRootBounds)

theorem one_lt_C_sin_profile (hr : r ∈ Icc (82 / 100 : ℝ) (204 / 100)) :
    1 < M.C_circ * sin r := by
  have hl : -(π / 2) ≤ (82 : ℝ) / 100 := by linarith [pi_pos]
  have hs : sin (82 / 100) ≤ sin r := by
    rcases le_total r (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two hl h hr.1
    rw [← sin_pi_sub r]
    exact sin_le_sin_of_le_of_le_pi_div_two hl (by linarith) (by linarith [hr.2, pi_gt_d4])
  have hs' : 0.7 < sin r := by
    linarith only [hs, sin_gt_sub_cube (show (0 : ℝ) < 82 / 100 by norm_num)]
  have h := mul_le_mul (C_bounds M).1.le hs'.le (by norm_num) (C_pos M).le
  exact lt_of_lt_of_le (by norm_num) h

theorem beta_isProfileRoot (hr : r ∈ domR) :
    IsProfileRoot (Q₁ M r) (M.C_circ * sin r) (M.V_fam M.C_circ r) (tan (beta M r / 2)) := by
  have hj := M.hbeta_mem _ M.hmatch.1.1 r hr
  exact ⟨one_lt_C_sin_profile M ⟨hr.1, by linarith [hr.2]⟩,
    ((M.hV_reg _ M.hmatch.1.1).2 r hr).1, tan_half_mem hj,
    profileFp_zero_of_min hj (M.hbeta_min _ M.hmatch.1.1 r hr)⟩

theorem b_isProfileRoot :
    IsProfileRoot (Q₁ M (T M)) (M.C_circ * M.a0) (M.C_circ * cos (T M) - 1) (tan (b M / 2)) := by
  have h := beta_isProfileRoot M (T_mem_domR M)
  have h₀ : M.V_fam M.C_circ (T M) = M.C_circ * cos (T M) - 1 := (M.hV_reg _ M.hmatch.1.1).1
  rw [sin_T, h₀] at h
  exact h

theorem beta_profileFpNum_signs (hr : r ∈ domR) (hj : j ∈ Ioo 0 P_pi2) :
    (0 < profileFpNum (Q₁ M r) (M.C_circ * sin r) (M.V_fam M.C_circ r) (tan (j / 2)) ↔
      j < beta M r) ∧
    (profileFpNum (Q₁ M r) (M.C_circ * sin r) (M.V_fam M.C_circ r) (tan (j / 2)) < 0 ↔
      beta M r < j) := by
  have hb : beta M r ∈ Ioo 0 P_pi2 := M.hbeta_mem _ M.hmatch.1.1 r hr
  have h := (beta_isProfileRoot M hr).signs (tan_half_mem hj)
  exact ⟨h.1.trans (tan_half_strictMono.lt_iff_lt hj hb),
    h.2.trans (tan_half_strictMono.lt_iff_lt hb hj)⟩

theorem crossingSigns_iff_profileFpNum :
    CrossingSigns M ↔
      0 < profileFpNum (Q₁ M gridLo) (M.C_circ * sin gridLo) (M.V_fam M.C_circ gridLo)
        (tan (T M / 2)) ∧
      profileFpNum (Q₁ M gridHi) (M.C_circ * sin gridHi) (M.V_fam M.C_circ gridHi)
        (tan (T M / 2)) < 0 := by
  have hl : gridLo ∈ domR := by norm_num [domR, gridLo]
  have hu : gridHi ∈ domR := by norm_num [domR, gridHi]
  rw [(beta_profileFpNum_signs M hl (T_acute M)).1, (beta_profileFpNum_signs M hu (T_acute M)).2]
  exact ⟨fun h => ⟨h.left, h.right⟩, fun h => ⟨h.1, h.2⟩⟩

variable {M} (P : ProfileBounds M)

theorem beta_ext_isProfileRoot (hr : r ∈ domExt M.a0) :
    IsProfileRoot (Q₁ M r) (M.C_circ * sin r) (P.V_ext r) (tan (P.beta_ext r / 2)) := by
  have hj := P.hbeta_ext_mem r hr
  exact ⟨one_lt_C_sin_profile M ⟨(T_mem_domR M).1.trans hr.1, hr.2⟩,
    (P.hV_ext_reg.2 r hr).1, tan_half_mem hj, profileFp_zero_of_min hj (P.hbeta_ext_min r hr)⟩

theorem beta_ext_eq_beta (he : r ∈ domExt M.a0) (hr : r ∈ domR) : P.beta_ext r = beta M r := by
  have h := beta_ext_isProfileRoot P he
  rw [P.hV_ext_agree r hr] at h
  exact tan_half_strictMono.injOn (P.hbeta_ext_mem r he) (M.hbeta_mem _ M.hmatch.1.1 r hr)
    ((beta_isProfileRoot M hr).unique h.mem h.zero)

end

end DelaunayDirect.MediumAngles
