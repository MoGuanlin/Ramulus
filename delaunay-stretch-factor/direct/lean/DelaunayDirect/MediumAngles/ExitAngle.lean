import DelaunayDirect.MediumAngles.FixedXSign

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

def exitAngle (M : MatchingRootBounds) (A : ℝ) : ℝ :=
  Function.invFunOn (fun f => f + sin f) (Icc 0 (T M)) (A - sin A)

def exitSlope (M : MatchingRootBounds) (A : ℝ) : ℝ :=
  (1 - cos A) / (1 + cos (exitAngle M A))

def exitShift (M : MatchingRootBounds) (A : ℝ) : ℝ := A - exitAngle M A

def exitCoord (M : MatchingRootBounds) (A x : ℝ) : ℝ := π - x - exitShift M A

def exitRatio (M : MatchingRootBounds) (A : ℝ) : ℝ := sin (exitAngle M A) / sin A

variable {M : MatchingRootBounds} {A : ℝ}

theorem add_sin_strictMono : StrictMonoOn (fun x => x + sin x) (Icc 0 P_pi2) := by
  intro x hx y hy h
  exact add_lt_add_of_lt_of_le h (sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans hx.1) hy.2 h.le)

theorem exitParam_strictMono (M : MatchingRootBounds) :
    StrictMonoOn (fun f => f + sin f) (Icc 0 (T M)) :=
  add_sin_strictMono.mono (Icc_subset_Icc_right (T_acute M).2.le)

theorem exitTarget_strictMono (M : MatchingRootBounds) :
    StrictMonoOn (fun A => A - sin A) (Icc (T M) (F M)) := by
  intro x hx y hy h
  have hg := (abs_lt.mp (positivePath_guard 0 ((T_acute M).1.le.trans hx.1)
    (hy.2.trans (F_mem M).2) h)).1
  dsimp only
  linarith only [hg]

theorem F_sub_sin (M : MatchingRootBounds) : F M - sin (F M) = T M + sin (T M) := by
  rw [sin_F, sin_T]
  linarith only [F_sub_T M]

private theorem exitTarget_mem (hA : A ∈ Icc (T M) (F M)) :
    A - sin A ∈ Ioc (0 + sin 0) (T M + sin (T M)) := by
  refine ⟨?_, ((exitTarget_strictMono M).monotoneOn hA
    (right_mem_Icc.mpr (T_lt_F M).le) hA.2).trans_eq (F_sub_sin M)⟩
  simpa only [sin_zero, zero_add] using sub_pos.mpr (sin_lt ((T_acute M).1.trans_le hA.1))

theorem exitAngle_spec (hA : A ∈ Icc (T M) (F M)) :
    exitAngle M A ∈ Ioc 0 (T M) ∧ exitAngle M A + sin (exitAngle M A) = A - sin A := by
  have hT := (T_acute M).1.le
  have ht := exitTarget_mem hA
  obtain ⟨f, hf, he⟩ := intermediate_value_Icc hT (continuous_id'.add continuous_sin).continuousOn
    (Ioc_subset_Icc_self ht)
  have h : exitAngle M A = f := by
    unfold exitAngle
    rw [← he]
    exact (exitParam_strictMono M).injOn.leftInvOn_invFunOn hf
  rw [h]
  exact ⟨⟨((exitParam_strictMono M).lt_iff_lt (left_mem_Icc.mpr hT) hf).mp
    (ht.1.trans_eq he.symm), hf.2⟩, he⟩

theorem exitAngle_mem (hA : A ∈ Icc (T M) (F M)) : exitAngle M A ∈ Ioc 0 (T M) :=
  (exitAngle_spec hA).1

theorem exitAngle_eq (hA : A ∈ Icc (T M) (F M)) :
    exitAngle M A + sin (exitAngle M A) = A - sin A := (exitAngle_spec hA).2

theorem exitAngle_unique (hA : A ∈ Icc (T M) (F M)) :
    ∃! f, f ∈ Icc 0 (T M) ∧ f + sin f = A - sin A := by
  have hf := Ioc_subset_Icc_self (exitAngle_mem hA)
  exact ⟨exitAngle M A, ⟨hf, exitAngle_eq hA⟩, fun _ h =>
    (exitParam_strictMono M).injOn h.1 hf (h.2.trans (exitAngle_eq hA).symm)⟩

theorem exitAngle_F (M : MatchingRootBounds) : exitAngle M (F M) = T M := by
  rw [exitAngle, F_sub_sin]
  exact (exitParam_strictMono M).injOn.leftInvOn_invFunOn (right_mem_Icc.mpr (T_acute M).1.le)

theorem exitAngle_strictMono (M : MatchingRootBounds) :
    StrictMonoOn (exitAngle M) (Icc (T M) (F M)) := by
  intro x hx y hy hxy
  apply ((exitParam_strictMono M).lt_iff_lt (Ioc_subset_Icc_self (exitAngle_mem hx))
    (Ioc_subset_Icc_self (exitAngle_mem hy))).mp
  rw [exitAngle_eq hx, exitAngle_eq hy]
  exact exitTarget_strictMono M hx hy hxy

theorem exitAngle_lt_T (hA : A ∈ Ico (T M) (F M)) : exitAngle M A < T M :=
  ((exitAngle_strictMono M) (Ico_subset_Icc_self hA)
    (right_mem_Icc.mpr (T_lt_F M).le) hA.2).trans_eq (exitAngle_F M)

theorem exitSlope_den_pos (hA : A ∈ Icc (T M) (F M)) : 0 < 1 + cos (exitAngle M A) := by
  have hf := end_acute (exitAngle_mem hA)
  exact add_pos one_pos (cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hf.1, hf.2⟩)

theorem addSinInverse_hasDerivWithinAt {c f : ℝ} (hc : c ≤ P_pi2) (hf : f ∈ Icc 0 c) :
    HasDerivWithinAt (Function.invFunOn (fun y => y + sin y) (Icc 0 c))
      (1 + cos f)⁻¹ (Icc (0 + sin 0) (c + sin c)) (f + sin f) := by
  have hm := add_sin_strictMono.mono (Icc_subset_Icc_right hc)
  have hn := (add_pos_of_pos_of_nonneg one_pos (cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hf.1, hf.2.trans hc⟩)).ne'
  exact hasDerivWithinAt_of_param (X := fun y => y + sin y) (Y := id)
    (f := Function.invFunOn (fun y => y + sin y) (Icc 0 c)) (m := (1 + cos f)⁻¹)
    (continuous_id'.add continuous_sin).continuousOn hm hf
    ((hasDerivAt_id' _).fun_add (hasDerivAt_sin _)).hasDerivWithinAt hn
    (by rw [inv_mul_cancel₀ hn]; exact hasDerivWithinAt_id _ _)
    (fun _ h => hm.injOn.leftInvOn_invFunOn h)

theorem exitAngle_hasDerivWithinAt (hA : A ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (exitAngle M) (exitSlope M A) (Icc (T M) (F M)) A := by
  have hinv := addSinInverse_hasDerivWithinAt (T_acute M).2.le
    (Ioc_subset_Icc_self (exitAngle_mem hA))
  have ht := (hasDerivAt_id' A).fun_sub (hasDerivAt_sin A)
  refine (hinv.comp_of_eq A ht.hasDerivWithinAt
    (fun _ h => Ioc_subset_Icc_self (exitTarget_mem h)) (exitAngle_eq hA)).congr_deriv ?_
  rw [exitSlope, div_eq_mul_inv, mul_comm]

theorem exitAngle_continuous (M : MatchingRootBounds) :
    ContinuousOn (exitAngle M) (Icc (T M) (F M)) :=
  fun _ hA => (exitAngle_hasDerivWithinAt hA).continuousWithinAt

theorem exitAngle_image (M : MatchingRootBounds) :
    exitAngle M '' Icc (T M) (F M) = Icc (exitAngle M (T M)) (T M) := by
  rw [(exitAngle_continuous M).image_Icc_of_monotoneOn (T_lt_F M).le
    (exitAngle_strictMono M).monotoneOn, exitAngle_F]

theorem exitAngle_hasDerivAt (hA : A ∈ Ioo (T M) (F M)) :
    HasDerivAt (exitAngle M) (exitSlope M A) A :=
  (exitAngle_hasDerivWithinAt (Ioo_subset_Icc_self hA)).hasDerivAt (Icc_mem_nhds hA.1 hA.2)

theorem exitSlope_hasDerivWithinAt (hA : A ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (exitSlope M)
      ((sin A + sin (exitAngle M A) * exitSlope M A ^ 2) / (1 + cos (exitAngle M A)))
      (Icc (T M) (F M)) A := by
  have hn := (exitSlope_den_pos hA).ne'
  have hd := (exitAngle_hasDerivWithinAt hA).cos.const_add 1
  refine (((hasDerivAt_cos A).hasDerivWithinAt.const_sub 1).fun_div hd hn).congr_deriv ?_
  unfold exitSlope
  field_simp
  ring

theorem exitSlope_continuous (M : MatchingRootBounds) :
    ContinuousOn (exitSlope M) (Icc (T M) (F M)) :=
  fun _ hA => (exitSlope_hasDerivWithinAt hA).continuousWithinAt

theorem exitSlope_hasDerivAt (hA : A ∈ Ioo (T M) (F M)) :
    HasDerivAt (exitSlope M)
      ((sin A + sin (exitAngle M A) * exitSlope M A ^ 2) / (1 + cos (exitAngle M A))) A :=
  (exitSlope_hasDerivWithinAt (Ioo_subset_Icc_self hA)).hasDerivAt (Icc_mem_nhds hA.1 hA.2)

theorem exitSlope_pos (hA : A ∈ Icc (T M) (F M)) : 0 < exitSlope M A := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl (hA.2.trans (F_mem M).2)
    ((T_acute M).1.trans_le hA.1)
  rw [cos_zero] at hc
  exact div_pos (sub_pos.mpr hc) (exitSlope_den_pos hA)

theorem exitSlope_F (M : MatchingRootBounds) : exitSlope M (F M) = 1 := by
  have hn := (exitSlope_den_pos (right_mem_Icc.mpr (T_lt_F M).le)).ne'
  rw [exitSlope, div_eq_one_iff_eq hn, exitAngle_F, F, cos_pi_sub, sub_neg_eq_add]

theorem exitSlope_lt_one (hA : A ∈ Ico (T M) (F M)) : exitSlope M A < 1 := by
  have hf := exitAngle_mem (Ico_subset_Icc_self hA)
  have hsum : A < π - exitAngle M A := hA.2.trans_le (sub_le_sub_left hf.2 _)
  have hc := cos_lt_cos_of_nonneg_of_le_pi ((T_acute M).1.le.trans hA.1)
    (sub_le_self π hf.1.le) hsum
  rw [cos_pi_sub] at hc
  exact (div_lt_one (exitSlope_den_pos (Ico_subset_Icc_self hA))).mpr (by linarith only [hc])

theorem exitSlope_le_one (hA : A ∈ Icc (T M) (F M)) : exitSlope M A ≤ 1 := by
  rcases hA.2.eq_or_lt with rfl | h
  · exact (exitSlope_F M).le
  exact (exitSlope_lt_one ⟨hA.1, h⟩).le

theorem exitSlope_eq_one_iff (hA : A ∈ Icc (T M) (F M)) : exitSlope M A = 1 ↔ A = F M := by
  refine ⟨fun he => hA.2.eq_or_lt.resolve_right ?_, ?_⟩
  · exact fun h => (exitSlope_lt_one ⟨hA.1, h⟩).ne he
  · rintro rfl
    exact exitSlope_F M

theorem exitShift_eq (hA : A ∈ Icc (T M) (F M)) :
    exitShift M A = sin A + sin (exitAngle M A) := by
  unfold exitShift
  linarith only [exitAngle_eq hA]

theorem exitShift_hasDerivWithinAt (hA : A ∈ Icc (T M) (F M)) :
    HasDerivWithinAt (exitShift M) (1 - exitSlope M A) (Icc (T M) (F M)) A :=
  (hasDerivAt_id' A).hasDerivWithinAt.fun_sub (exitAngle_hasDerivWithinAt hA)

theorem exitShift_strictMono (M : MatchingRootBounds) :
    StrictMonoOn (exitShift M) (Icc (T M) (F M)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..) (f' := fun A => 1 - exitSlope M A)
    (fun _ h => (exitShift_hasDerivWithinAt h).continuousWithinAt)
    (fun _ h => (exitShift_hasDerivWithinAt (interior_subset h)).mono interior_subset) ?_
  intro A hA
  rw [interior_Icc] at hA
  exact sub_pos.mpr (exitSlope_lt_one ⟨hA.1.le, hA.2⟩)

theorem exitShift_F (M : MatchingRootBounds) : exitShift M (F M) = 2 * M.a0 := by
  rw [exitShift, exitAngle_F, F_sub_T]

theorem exitShift_mem (hA : A ∈ Icc (T M) (F M)) :
    exitShift M A ∈ Icc (T M - exitAngle M (T M)) (2 * M.a0) := by
  have hm := (exitShift_strictMono M).monotoneOn
  exact ⟨hm (left_mem_Icc.mpr (T_lt_F M).le) hA hA.1,
    (hm hA (right_mem_Icc.mpr (T_lt_F M).le) hA.2).trans_eq (exitShift_F M)⟩

theorem exitShift_lt_P (hA : A ∈ Icc (T M) (F M)) : exitShift M A < P_pi2 :=
  (exitShift_mem hA).2.trans_lt (two_a_lt M)

theorem a_le_middle_sin (hA : A ∈ Icc (T M) (F M)) : M.a0 ≤ sin A := by
  have hT := (neg_nonpos.mpr pi_div_two_pos.le).trans (T_acute M).1.le
  rw [← sin_T M]
  rcases le_total A (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two hT h hA.1
  rw [← sin_pi_sub A]
  exact sin_le_sin_of_le_of_le_pi_div_two hT (by linarith only [h]) (le_sub_comm.mp hA.2)

theorem two_exitAngle_lt (hA : A ∈ Icc (T M) (F M)) : 2 * exitAngle M A < A := by
  have hp := half_pos ((T_acute M).1.trans_le hA.1)
  have hu : A / 2 ≤ 6 / 5 := by
    linarith only [hA.2, F_sub_T M, (T_bounds M).2, M.ha0_root.2.1]
  have hc : (A / 2) ^ 3 / 6 < M.a0 := by
    linarith only [pow_le_pow_left₀ hp.le hu 3, M.ha0_root.1]
  have hh : A / 2 ∈ Icc 0 P_pi2 :=
    ⟨hp.le, div_le_div_of_nonneg_right (hA.2.trans (F_mem M).2) (by norm_num)⟩
  have hf := Ioo_subset_Icc_self (end_acute (exitAngle_mem hA))
  have hlt : exitAngle M A < A / 2 := by
    apply (add_sin_strictMono.lt_iff_lt hf hh).mp
    rw [exitAngle_eq hA]
    linarith only [sin_gt_sub_cube hp, hc, a_le_middle_sin hA]
  linarith only [hlt]

theorem exitAngle_lt_shift (hA : A ∈ Icc (T M) (F M)) : exitAngle M A < exitShift M A := by
  unfold exitShift
  linarith only [two_exitAngle_lt hA]

end

end DelaunayDirect.MediumAngles
