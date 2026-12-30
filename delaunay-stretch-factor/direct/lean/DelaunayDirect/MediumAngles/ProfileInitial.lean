import DelaunayDirect.MediumAngles.ProfileOptimizer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

theorem cosineGap_strictAnti : StrictAntiOn (fun x => cos x - x) (Icc 0 π) :=
  fun _ hx _ hy h => sub_lt_sub (strictAntiOn_cos hx hy h) h

theorem cosineRoot_bracket {a l u : ℝ} (ha : IsCosineRoot a)
    (hl : l ∈ Icc 0 π) (hu : u ∈ Icc 0 π) (hl' : l < cos l) (hu' : cos u < u) :
    a ∈ Ioo l u := by
  have hm : a ∈ Icc 0 π := ⟨by linarith [ha.1], by linarith [ha.2.1, pi_gt_three]⟩
  have he : cos a - a = 0 := sub_eq_zero.mpr ha.2.2
  exact ⟨(cosineGap_strictAnti.lt_iff_gt hm hl).mp (he.trans_lt (sub_pos.mpr hl')),
    (cosineGap_strictAnti.lt_iff_gt hu hm).mp ((sub_neg.mpr hu').trans_eq he.symm)⟩

theorem cosineRoot_bounds {a : ℝ} (ha : IsCosineRoot a) :
    a ∈ Ioo 0.73908513321516064165531208767387340401341175890075
      0.73908513321516064165531208767387340401341175890076 := by
  refine cosineRoot_bracket ha ?_ ?_ ?_ ?_
  · exact ⟨by norm_num, le_trans (by norm_num) pi_gt_three.le⟩
  · exact ⟨by norm_num, le_trans (by norm_num) pi_gt_three.le⟩
  · refine lt_trans ?_ (sum_lt_cos (n := 22) (by norm_num) (by decide) (by decide))
    norm_num [Finset.sum_range_succ]
  · refine lt_trans (cos_lt_sum (n := 21) (by norm_num) (by decide) (by decide)) ?_
    norm_num [Finset.sum_range_succ]

variable (M : MatchingRootBounds)

theorem a0_decimal_bounds :
    M.a0 ∈ Ioo 0.7390851332151606 0.7390851332151607 :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) (cosineRoot_bounds M.ha0_root)

theorem a0_bounds : M.a0 ∈ Ioo 0.7390851 0.7390852 :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) (a0_decimal_bounds M)

theorem T_initial_bounds : T M ∈ Ioo 0.8317111935797359 0.8317111935797361 := by
  have ht : T M + M.a0 = π / 2 := T_add_a M
  obtain ⟨hl, hu⟩ := a0_decimal_bounds M
  exact ⟨by linarith only [ht, hu, pi_gt_d20], by linarith only [ht, hl, pi_lt_d20]⟩

theorem cos_T_decimal_bounds :
    cos (T M) ∈ Ioo 0.673612029183214 0.673612029183215 := by
  have hc := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (T_acute M).1,
    (T_acute M).2⟩
  have ha : 0 ≤ M.a0 := by linarith [M.ha0_root.1]
  obtain ⟨hl, hu⟩ := a0_decimal_bounds M
  constructor
  · rw [← sq_lt_sq₀ (by norm_num) hc.le, cos_sq', sin_T]
    linarith only [pow_le_pow_left₀ ha hu.le 2]
  · rw [← sq_lt_sq₀ hc.le (by norm_num), cos_sq', sin_T]
    linarith only [pow_le_pow_left₀ (by norm_num) hl.le 2]

theorem cos_T_bounds : cos (T M) ∈ Ioo 0.6736119 0.6736121 :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) (cos_T_decimal_bounds M)

theorem C_mul_mem {x l u : ℝ} (hl : 0 ≤ l) (hx : x ∈ Ioo l u) :
    M.C_circ * x ∈ Ioo (C_lo15 * l) (C_hi15 * u) := by
  have hu := hl.trans (hx.1.trans hx.2).le
  exact ⟨(mul_le_mul_of_nonneg_right M.hC_lo.le hl).trans_lt
      (mul_lt_mul_of_pos_left hx.1 (C_pos M)),
    (mul_lt_mul_of_pos_left hx.2 (C_pos M)).trans_le
      (mul_le_mul_of_nonneg_right M.hC_hi.le hu)⟩

theorem C_cos_T_bounds :
    M.C_circ * cos (T M) ∈ Ioo 1.073399826689 1.073399826691 :=
  Ioo_subset_Ioo (by norm_num [C_lo15]) (by norm_num [C_hi15])
    (C_mul_mem M (by norm_num) (cos_T_decimal_bounds M))

theorem C_a0_bounds :
    M.C_circ * M.a0 ∈ Ioo 1.177731126422 1.177731126425 :=
  Ioo_subset_Ioo (by norm_num [C_lo15]) (by norm_num [C_hi15])
    (C_mul_mem M (by norm_num) (a0_decimal_bounds M))

theorem Q₁_T_bounds : Q₁ M (T M) ∈ Ioo 2.073399826689 2.073399826691 := by
  obtain ⟨hl, hu⟩ := C_cos_T_bounds M
  unfold Q₁
  constructor <;> linarith only [hl, hu]

theorem initialValue_bounds :
    M.C_circ * cos (T M) - 1 ∈ Ioo 0.073399826689 0.073399826691 := by
  obtain ⟨hl, hu⟩ := C_cos_T_bounds M
  constructor <;> linarith only [hl, hu]

theorem V_T_bounds :
    M.V_fam M.C_circ (T M) ∈ Ioo 0.073399826689 0.073399826691 := by
  have he : M.V_fam M.C_circ (T M) = M.C_circ * cos (T M) - 1 := (M.hV_reg _ M.hmatch.1.1).1
  rw [he]
  exact initialValue_bounds M

theorem initialFpNum_start {A B w : ℝ}
    (hA : A ∈ Icc 2.073399826689 2.073399826691)
    (hB : B ∈ Icc 1.177731126422 1.177731126425)
    (hw : w ∈ Icc 0.073399826689 0.073399826691) :
    0 < profileFpNum A B w (1 / 32) ∧ profileFpNum A B w (3 / 4) < 0 := by
  constructor
  · refine lt_of_lt_of_le ?_ (profileFpNum_mono (by norm_num) hA.1 hB.2 hw.1)
    norm_num [profileFpNum]
  · refine lt_of_le_of_lt (profileFpNum_mono (by norm_num) hA.2 hB.1 hw.2) ?_
    norm_num [profileFpNum]

theorem tan_half_b_start : tan (b M / 2) ∈ Ioo (1 / 32 : ℝ) (3 / 4) := by
  obtain ⟨hl, hu⟩ := initialFpNum_start (Ioo_subset_Icc_self (Q₁_T_bounds M))
    (Ioo_subset_Icc_self (C_a0_bounds M)) (Ioo_subset_Icc_self (initialValue_bounds M))
  exact (b_isProfileRoot M).bracket (by norm_num) (by norm_num) hl hu

theorem initialFpNum_pos :
    0 < profileFpNum 2.073399826689 1.177731126425 0.073399826689 0.59214 := by
  norm_num [profileFpNum]

theorem initialFpNum_neg :
    profileFpNum 2.073399826691 1.177731126422 0.073399826691 0.59215 < 0 := by
  norm_num [profileFpNum]

theorem tan_half_b_bounds : tan (b M / 2) ∈ Ioo 0.59214 0.59215 :=
  (b_isProfileRoot M).bracket_of_bounds
    (Ioo_subset_Icc_self (Q₁_T_bounds M)) (Ioo_subset_Icc_self (C_a0_bounds M))
    (Ioo_subset_Icc_self (initialValue_bounds M))
    (by norm_num) (by norm_num) initialFpNum_pos initialFpNum_neg

end

end DelaunayDirect.MediumAngles
