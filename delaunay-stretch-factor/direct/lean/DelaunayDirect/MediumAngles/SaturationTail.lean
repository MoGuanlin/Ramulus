import DelaunayDirect.MediumAngles.ExitGap

namespace DelaunayDirect.MediumAngles

open Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x y s : ℝ}

theorem pi_sub_R_mem : π - P.R_zero ∈ Ioo (T M) (π / 2) := by
  have h := (R_mem P).2
  unfold F at h
  constructor <;> linarith only [h, pi_lt_d4, P.hR_bounds.1]

theorem reflected_profile_subset :
    Icc (T M) (π - P.R_zero) ⊆ Icc (T M) P.R_zero :=
  Icc_subset_Icc_right (by linarith only [(pi_sub_R_mem P).2])

theorem G_hasDerivWithinAt_profile (hy : y ∈ Icc (T M) P.R_zero) :
    HasDerivWithinAt (G P) (M.C_circ * sin y + deriv P.V_ext y) (Icc (T M) P.R_zero) y := by
  have hc := ((hasDerivAt_cos y).const_mul M.C_circ).const_sub 1
  rw [mul_neg, neg_neg] at hc
  exact hc.hasDerivWithinAt.fun_add (B_profile_hasDerivWithinAt P hy)

theorem G_profile_slope_pos (hy : y ∈ Icc (T M) P.R_zero) :
    0 < M.C_circ * sin y + deriv P.V_ext y :=
  lt_trans (by norm_num) (P.hG_deriv_bounds y (profile_mem_domExt P hy)).1

theorem G_slope_jump_T :
    HasDerivWithinAt (G P) 0 (Iic (T M)) (T M) ∧
    HasDerivWithinAt (G P) (M.C_circ * sin (T M) + deriv P.V_ext (T M)) (Ici (T M)) (T M) ∧
    0 < M.C_circ * sin (T M) + deriv P.V_ext (T M) := by
  have ht := left_mem_Icc.mpr (R_mem P).1.le
  exact ⟨(hasDerivWithinAt_const _ _ _).congr_of_mem (fun _ => G_zero P) self_mem_Iic,
    (G_hasDerivWithinAt_profile P ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (R_mem P).1),
    G_profile_slope_pos P ht⟩

theorem G_strictMono_profile : StrictMonoOn (G P) (Icc (T M) P.R_zero) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
    (f' := fun y => M.C_circ * sin y + deriv P.V_ext y)
    (fun _ h => (G_hasDerivWithinAt_profile P h).continuousWithinAt)
    (fun _ h => (G_hasDerivWithinAt_profile P (interior_subset h)).mono interior_subset)
    (fun _ h => G_profile_slope_pos P (interior_subset h))

theorem G_profile_curvature (hy : y ∈ Icc (T M) (π - P.R_zero)) :
    HasDerivAt (fun z => M.C_circ * sin z + deriv P.V_ext z)
      (M.C_circ * cos y + deriv (deriv P.V_ext) y) y ∧
    0 < M.C_circ * cos y + deriv (deriv P.V_ext) y := by
  have hv := P.hV_ext_convex y (profile_mem_domExt P (reflected_profile_subset P hy))
  have hc := cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ((T_acute M).1.trans_le hy.1),
      hy.2.trans_lt (pi_sub_R_mem P).2⟩
  exact ⟨((hasDerivAt_sin y).const_mul M.C_circ).fun_add
    (differentiableAt_of_deriv_ne_zero hv.ne').hasDerivAt, add_pos (mul_pos (C_pos M) hc) hv⟩

theorem G_convexOn_profile : ConvexOn ℝ (Icc (T M) (π - P.R_zero)) (G P) := by
  have hsub := reflected_profile_subset P
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
    (f' := fun y => M.C_circ * sin y + deriv P.V_ext y)
    (f'' := fun y => M.C_circ * cos y + deriv (deriv P.V_ext) y)
    (fun _ h => ((G_hasDerivWithinAt_profile P (hsub h)).mono hsub).continuousWithinAt)
    (fun _ h => (G_hasDerivWithinAt_profile P (hsub (interior_subset h))).mono
      (interior_subset.trans hsub))
    (fun _ h => (G_profile_curvature P (interior_subset h)).1.hasDerivWithinAt)
    (fun _ h => (G_profile_curvature P (interior_subset h)).2.le)

theorem G_convexOn_reflected :
    ConvexOn ℝ (Icc (-saturationCap) (π - P.R_zero)) (G P) := by
  have hclip : ConvexOn ℝ (Icc (-saturationCap) (π - P.R_zero)) (fun y => max y (T M)) :=
    (convexOn_id (convex_Icc ..)).sup (convexOn_const _ (convex_Icc ..))
  have him : (fun y => max y (T M)) '' Icc (-saturationCap) (π - P.R_zero) =
      Icc (T M) (π - P.R_zero) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨le_max_right .., max_le hz.2 (pi_sub_R_mem P).1.le⟩
    intro hy
    have ht := (neg_nonpos.mpr saturationCap_acute.1.le).trans (T_acute M).1.le
    exact ⟨y, Icc_subset_Icc_left ht hy, max_eq_left hy.1⟩
  have hc := G_convexOn_profile P
  have hm := (G_strictMono_profile P).monotoneOn.mono (reflected_profile_subset P)
  rw [← him] at hc hm
  refine (hc.comp hclip hm).congr ?_
  intro y _
  rw [Function.comp_apply]
  rcases le_total y (T M) with h | h
  · rw [max_eq_right h, G_zero P le_rfl, G_zero P h]
  rw [max_eq_left h]

theorem saturationRatio_nonneg (hs : s ∈ Icc 0 saturationCap) :
    0 ≤ sin (saturationAngle s) / sin s := by
  have hd := (saturationAngle_spec hs).1
  have hπ := hs.2.trans (saturationCap_acute.2.trans (half_lt_self pi_pos)).le
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hd.1 (hd.2.trans hπ))
    (sin_nonneg_of_nonneg_of_le_pi hs.1 hπ)

theorem saturationTrial_arg_mem_tail (hx : x ∈ Icc P.R_zero (F M))
    (hs : s ∈ Icc 0 saturationCap) :
    π - x - s + saturationAngle s ∈ Icc (-saturationCap) (π - P.R_zero) := by
  have hπ := Icc_subset_Icc ((T_acute M).1.trans (R_mem P).1).le (F_mem M).2 hx
  exact ⟨(saturationTrial_arg_mem hπ hs).1, by
    linarith only [hx.1, (saturationAngle_spec hs).1.2]⟩

theorem saturationTrial_convexOn_tail (hs : s ∈ Icc 0 saturationCap) :
    ConvexOn ℝ (Icc P.R_zero (F M)) (fun x => saturationTrial P x s) := by
  let y : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ π - AffineMap.id ℝ ℝ -
    AffineMap.const ℝ ℝ s + AffineMap.const ℝ ℝ (saturationAngle s)
  have hsub : Icc P.R_zero (F M) ⊆ y ⁻¹' Icc (-saturationCap) (π - P.R_zero) :=
    fun _ hx => saturationTrial_arg_mem_tail P hx hs
  exact (((G_convexOn_reflected P).comp_affineMap y).subset hsub (convex_Icc ..)).smul
    (saturationRatio_nonneg hs)

theorem saturationTrial_zero_of_F_le (hx : F M ≤ x) (hs : s ∈ Icc 0 saturationCap) :
    saturationTrial P x s = 0 := by
  unfold F at hx
  have hy : π - x - s + saturationAngle s ≤ T M := by
    linarith only [hx, (saturationAngle_spec hs).1.2]
  rw [saturationTrial, G_zero P hy, mul_zero]

theorem saturationTrial_le_chord (hx : x ∈ Icc P.R_zero (F M))
    (hs : s ∈ Icc 0 saturationCap) :
    saturationTrial P x s ≤
      (1 - (x - P.R_zero) / (F M - P.R_zero)) * saturationTrial P P.R_zero s := by
  let q := (x - P.R_zero) / (F M - P.R_zero)
  have hw := sub_pos.mpr (R_mem P).2
  have hq : q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le, (div_le_one hw).mpr (sub_le_sub_right hx.2 _)⟩
  have he : (1 - q) * P.R_zero + q * F M = x := by
    calc
      _ = P.R_zero + q * (F M - P.R_zero) := by ring
      _ = x := by simp only [q, div_mul_cancel₀ _ hw.ne', add_sub_cancel]
  have hc := (saturationTrial_convexOn_tail P hs).2 (left_mem_Icc.mpr (R_mem P).2.le)
    (right_mem_Icc.mpr (R_mem P).2.le) (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel ..)
  simpa only [smul_eq_mul, he, saturationTrial_zero_of_F_le P le_rfl hs, mul_zero, add_zero]
    using hc

theorem saturationGap_tail_chord (hx : x ∈ Icc P.R_zero (F M))
    (hs : s ∈ Icc 0 saturationCap) :
    (1 - (x - P.R_zero) / (F M - P.R_zero)) *
        (B P P.R_zero - saturationTrial P P.R_zero s) ≤ B P x - saturationTrial P x s := by
  rw [mul_sub, B_profile P (right_mem_Icc.mpr (R_mem P).1.le)]
  exact sub_le_sub ((le_div_iff₀ (VR_pos P)).mp (B_tail_ratio P hx))
    (saturationTrial_le_chord P hx hs)

theorem saturationTrial_lt_tail_of_lt_R (hx : x ∈ Ico P.R_zero (F M))
    (hs : s ∈ Icc 0 saturationCap) (hR : saturationTrial P P.R_zero s < B P P.R_zero) :
    saturationTrial P x s < B P x := by
  have hq := (div_lt_one (sub_pos.mpr (R_mem P).2)).mpr (sub_lt_sub_right hx.2 P.R_zero)
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hq) (sub_pos.mpr hR)).trans_le
    (saturationGap_tail_chord P (Ico_subset_Icc_self hx) hs))

end

end DelaunayDirect.MediumAngles
