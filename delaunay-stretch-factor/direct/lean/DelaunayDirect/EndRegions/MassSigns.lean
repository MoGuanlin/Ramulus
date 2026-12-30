import DelaunayDirect.EndRegions.RawReward

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x a : ℝ}

lemma m_lt_one_of_add_le (hx : x ∈ Icc (T M) (F M)) (ha : a ∈ Ioc 0 bCap)
    (h : x + a ≤ 2.1) : m P x a < 1 := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  have hcos : -0.53 < cos 2.1 := by
    have hs := sin_lt (show 0 < 2.1 - π / 2 by linarith [pi_lt_d4])
    rw [sin_sub_pi_div_two] at hs
    linarith [pi_gt_d4]
  have ht := cos_le_cos_of_nonneg_of_le_pi
    (by linarith [M.hr0_bounds, hx.1, ha.1] : 0 ≤ x + a) (by linarith [pi_gt_d4]) h
  apply sub_neg.mp
  rw [← mul_lt_mul_iff_right₀ (by positivity : 0 < 1 + cos a), mul_zero,
    mass_test_middle P hx ha]
  have hb := B_bounds P hx
  linarith [mul_le_mul_of_nonneg_right (cos_le_one a) hb.1, hb.2,
    mul_nonpos_of_nonneg_of_nonpos (sin_pos_on_cap ha).le (B'_bounds P hx).2,
    mul_lt_mul_of_pos_left (hcos.trans_le ht) (C_pos M), (C_bounds M).2]

private lemma cos_near_pi {u v : ℝ} (hv : v ≤ π) (h : |π - u| ≤ v) :
    cos v ≤ -cos u := by
  rw [← cos_pi_sub, ← cos_abs (π - u)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hv h

lemma one_lt_m_of_le_add (hx : x ∈ Icc (T M) (F M)) (ha : a ∈ Ioc 0 bCap)
    (h : 2.5 ≤ x + a) : 1 < m P x a := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  have hf : F M + bCap < 2 * π - 2.5 := by
    unfold F bCap
    linarith [M.hr0_bounds, pi_gt_d4]
  have ht := cos_near_pi (u := x + a) (v := π - 2.5) (by linarith)
    (abs_le.mpr ⟨by linarith [hx.2, ha.2], by linarith⟩)
  have hcos : cos (x + a) < -0.79 := by
    nlinarith [one_sub_sq_div_two_le_cos (x := π - 2.5), pi_lt_d4, pi_gt_d4]
  apply sub_pos.mp
  rw [← mul_pos_iff_of_pos_left (by positivity : 0 < 1 + cos a), mass_test_middle P hx ha]
  have hb := B'_bounds P hx
  linarith [mul_nonneg hc.le (B_bounds P hx).1, hb.1,
    mul_le_mul_of_nonpos_right (sin_le_one a) hb.2,
    mul_lt_mul_of_pos_left hcos (C_pos M), (C_bounds M).1]

lemma m_T_bounds (ha : a ∈ Ioc 0 bCap) : 0 < m P (T M) a ∧ m P (T M) a < 1 := by
  have hx : T M ∈ Icc (T M) (F M) := ⟨le_rfl, (cuts M).2.1.le⟩
  refine ⟨?_, m_lt_one_of_add_le P hx ha ?_⟩
  · rw [m, Gslope_middle P hx, massWith, G_left P le_rfl, mul_zero, zero_add]
    have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
    exact div_pos (mul_pos (sin_pos_on_cap ha) (by linarith [(G'_bounds P hx).1])) (by positivity)
  have hb := ha.2
  unfold bCap at hb
  linarith [M.hr0_bounds]

include P in
lemma tail_cos_bound (hx : x ∈ Icc (F M) (π + bCap)) :
    0.013 < -1 - M.C_circ * cos x := by
  have ht : π - T M ≤ x := hx.1
  have hc := cos_near_pi (u := x) (v := bCap) (by linarith [bCap_lt_half_pi, pi_pos])
    (abs_le.mpr ⟨by linarith [hx.2], by linarith [(T_bounds M).2]⟩)
  have hb : 1013 / 1000 < M.C_circ * cos bCap := P.hcos_bcap
  linarith [mul_le_mul_of_nonneg_left hc (C_pos M).le]

include P in
private lemma right_cos_bound (hx : x ∈ Icc (F M) π) (ha : a ∈ Ioc 0 bCap) :
    0.013 < -1 - M.C_circ * cos (x + a) :=
  tail_cos_bound P ⟨hx.1.trans (le_add_of_nonneg_right ha.1.le), add_le_add hx.2 ha.2⟩

lemma one_lt_mass_right (hx : x ∈ Icc (F M) π) (ha : a ∈ Ioc 0 bCap) :
    1 < massWith P x a (M.C_circ * sin x) := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  apply sub_pos.mp
  rw [← mul_pos_iff_of_pos_left (by positivity : 0 < 1 + cos a), mass_test_right P hx.1 ha]
  linarith [right_cos_bound P hx ha]

lemma m_F_bounds (ha : a ∈ Ioc 0 bCap) :
    1 < m P (F M) a ∧ m P (F M) a < massWith P (F M) a (M.C_circ * sin (F M)) := by
  have hx : F M ∈ Icc (T M) (F M) := ⟨(cuts M).2.1.le, le_rfl⟩
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  have hb := B'_quad_bounds P (x := F M) ⟨(R_lt_F P).le, le_rfl⟩
  constructor
  · apply sub_pos.mp
    rw [← mul_pos_iff_of_pos_left (by positivity : 0 < 1 + cos a), mass_test_middle P hx ha,
      B_right P le_rfl, mul_zero]
    linarith [right_cos_bound P ⟨le_rfl, (cuts M).2.2.le⟩ ha,
      mul_le_mul_of_nonpos_right (sin_le_one a) hb.2, hb.1]
  rw [m, Gslope_middle P hx, massWith, massWith, G', B'_quad P (R_lt_F P).le]
  have hn := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (curvature_bounds P).1)
    (sub_pos.mpr (R_lt_F P))
  exact div_lt_div_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_left (add_lt_of_neg_right _ hn) (sin_pos_on_cap ha)) _) (by positivity)

lemma one_lt_m_above (hx : x ∈ Icc (F M) π) (ha : a ∈ Ioc 0 bCap) : 1 < m P x a := by
  rcases hx.1.eq_or_lt with h | h
  · subst x
    exact (m_F_bounds P ha).1
  rw [m, Gslope, ite_eq_right ((cuts M).2.1.trans h).not_gt, ite_eq_right h.not_ge]
  exact one_lt_mass_right P hx ha

end DelaunayDirect.EndRegions
