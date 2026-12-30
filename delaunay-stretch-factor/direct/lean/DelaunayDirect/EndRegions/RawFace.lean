import DelaunayDirect.EndRegions.RawFaceTail

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x a : ℝ}

lemma deriv_V_eq_min (hx : x ∈ domExt M.a0) :
    deriv P.V_ext x = odeObj M.C_circ x (P.V_ext x) (P.beta_ext x) := by
  have hmin : IsLeast {y | ∃ j ∈ Ioo (0 : ℝ) P_pi2, y = odeObj M.C_circ x (P.V_ext x) j}
      (odeObj M.C_circ x (P.V_ext x) (P.beta_ext x)) := by
    refine ⟨⟨_, P.hbeta_ext_mem x hx, rfl⟩, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact P.hbeta_ext_min x hx j hj
  have hu : UniqueDiffWithinAt ℝ (domExt M.a0) x :=
    uniqueDiffOn_Icc ((T_lt_R P).trans (R_lt_ext P)) x hx
  exact (hu.eq_deriv _ (V_hasDerivAt P hx).hasDerivWithinAt
    (P.hV_ext_reg.2 x hx).2).trans hmin.csInf_eq

lemma sin_mul_tan_half (ha : a ∈ Ioc 0 bCap) : sin a * tan (a / 2) = 1 - cos a := by
  have hc : 0 < cos (a / 2) :=
    cos_pos_on_cap ⟨by linarith [ha.1], by linarith [ha.1, ha.2]⟩
  have hs := sin_two_mul (a / 2)
  have ht := cos_two_mul_eq_one_sub (a / 2)
  rw [show 2 * (a / 2) = a by ring] at hs ht
  rw [hs, ht, tan_eq_sin_div_cos, mul_assoc (2 * _), mul_div_cancel₀ _ hc.ne']
  ring

lemma raw_face_regular (hx : x ∈ Icc (T M) P.R_zero) (ha : a ∈ Ioc 0 bCap) :
    (1 - cos a) * Q M (x + a) ≤ 2 * cos a * (B P x - sin a * B' P x) := by
  have he := mem_ext P hx
  have hj : a ∈ Ioo 0 P_pi2 := ⟨ha.1, ha.2.trans_lt bCap_lt_half_pi⟩
  have hd := (deriv_V_eq_min P he).le.trans (P.hbeta_ext_min x he a hj)
  have hs := sin_pos_on_cap ha
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  rw [B_regular P hx, B', ite_eq_left hx.2, ← sin_mul_tan_half ha]
  calc
    _ = 2 * cos a * (P.V_ext x - sin a * odeObj M.C_circ x (P.V_ext x) a) := by
      unfold odeObj Q
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hd hs.le)) (by positivity)

lemma raw_face_tail (hx : x ∈ Icc P.R_zero π) (ha : a ∈ Ioc 0 bCap) :
    (1 - cos a) * Q M (x + a) ≤ 2 * cos a * B P x := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  rcases le_or_gt (Q M (x + a)) 0 with hq | hq
  · have hb := B_nonneg P (((cuts M).1.trans (T_lt_R P)).le.trans hx.1)
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cos_le_one a)) hq).trans
      (mul_nonneg (by positivity) hb)
  obtain ⟨hp, hratio⟩ := Q_ratio_le_B_ratio P hx ha hq
  have hv : 0 < P.V_ext P.R_zero := by linarith [P.hVR_bounds]
  have hr : P.R_zero ∈ Icc (T M) P.R_zero := ⟨(T_lt_R P).le, le_rfl⟩
  have hR := raw_face_regular P hr ha
  rw [B_regular P hr, B', ite_eq_left hr.2, P.hR_deriv, mul_zero, sub_zero] at hR
  calc
    _ = (1 - cos a) * Q M (P.R_zero + a) * (Q M (x + a) / Q M (P.R_zero + a)) := by
      rw [mul_assoc, mul_div_cancel₀ _ hp.ne']
    _ ≤ 2 * cos a * P.V_ext P.R_zero * (B P x / P.V_ext P.R_zero) :=
      mul_le_mul hR hratio (div_pos hq hp).le (by positivity)
    _ = _ := by rw [mul_assoc (2 * _), mul_div_cancel₀ _ hv.ne']

lemma raw_face_middle (hx : x ∈ Icc (T M) (F M)) (ha : a ∈ Ioc 0 bCap) :
    (1 - cos a) * Q M (x + a) ≤ 2 * cos a * (B P x - sin a * B' P x) := by
  rcases le_total x P.R_zero with h | h
  · exact raw_face_regular P ⟨hx.1, h⟩ ha
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  have hs := mul_nonpos_of_nonneg_of_nonpos (sin_pos_on_cap ha).le (B'_bounds P hx).2
  exact (raw_face_tail P ⟨h, hx.2.trans (cuts M).2.2.le⟩ ha).trans
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hs)) (by positivity))

lemma raw_face_exterior (hx : x ∈ Icc (F M) π) (ha : a ∈ Ioc 0 bCap) :
    (1 - cos a) * Q M (x + a) ≤ 2 * cos a * (B P x - sin a * 0) := by
  rw [mul_zero, sub_zero]
  exact raw_face_tail P ⟨(R_lt_F P).le.trans hx.1, hx.2⟩ ha

lemma B_hasDerivWithinAt_right (hx : T M ≤ x) :
    HasDerivWithinAt (B P) (if x < F M then B' P x else 0) (Ici x) x := by
  split_ifs with hf
  · exact (B_hasDerivWithinAt P ⟨hx, hf.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hf) (Icc_subset_Icc hx le_rfl))
  exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem
    (fun _ hy => B_right P ((le_of_not_gt hf).trans hy)) self_mem_Ici

lemma B_hasDerivWithinAt_left (hx : T M < x) :
    HasDerivWithinAt (B P) (if x ≤ F M then B' P x else 0) (Iic x) x := by
  split_ifs with hf
  · exact (B_hasDerivWithinAt P ⟨hx.le, hf⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsLE hx) (Icc_subset_Icc le_rfl hf))
  apply HasDerivAt.hasDerivWithinAt
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (lt_of_not_ge hf)] with y hy using B_right P (le_of_lt hy)

theorem raw_face (hx : x ∈ Icc (T M) π) (ha : a ∈ Ioc 0 bCap) {d : ℝ}
    (hd : HasDerivWithinAt (B P) d (Ici x) x ∨
      (T M < x ∧ HasDerivWithinAt (B P) d (Iic x) x)) :
    (1 - cos a) * Q M (x + a) ≤ 2 * cos a * (B P x - sin a * d) := by
  rcases hd with h | ⟨ht, h⟩
  · rw [(uniqueDiffOn_Ici x x self_mem_Ici).eq_deriv _ h (B_hasDerivWithinAt_right P hx.1)]
    split_ifs with hf
    · exact raw_face_middle P ⟨hx.1, hf.le⟩ ha
    exact raw_face_exterior P ⟨le_of_not_gt hf, hx.2⟩ ha
  rw [(uniqueDiffOn_Iic x x self_mem_Iic).eq_deriv _ h (B_hasDerivWithinAt_left P ht)]
  split_ifs with hf
  · exact raw_face_middle P ⟨hx.1, hf⟩ ha
  exact raw_face_exterior P ⟨(lt_of_not_ge hf).le, hx.2⟩ ha

end DelaunayDirect.EndRegions
