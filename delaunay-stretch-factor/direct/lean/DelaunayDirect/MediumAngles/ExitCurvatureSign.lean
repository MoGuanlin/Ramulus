import DelaunayDirect.MediumAngles.ExitCurvature
import DelaunayDirect.MediumAngles.SaturationStrip

namespace DelaunayDirect.MediumAngles

open Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u A y f p q : ℝ}

theorem midSlope_nonpos (hy : y ∈ Icc (T M) (F M)) : midSlope P y ≤ 0 := by
  rcases le_total y P.R_zero with h | h
  · rw [midSlope_profile P h]
    have hR := profile_mem_domExt P (right_mem_Icc.mpr (R_mem P).1.le)
    exact ((V_ext_deriv_strictMono P).monotoneOn (profile_mem_domExt P ⟨hy.1, h⟩) hR h).trans_eq
      P.hR_deriv
  exact midSlope_tail_nonpos P h

theorem exitBracket_pos_iff {x : ℝ} (hs : 0 < sin x) :
    0 < q * sin x - p * cos x ↔ p * cot x < q := by
  rw [sub_pos, cot_eq_cos_div_sin, ← mul_div_assoc, div_lt_iff₀ hs]

theorem exitBracket_pos_of_T (hy : y ∈ Ico (T M) P.R_zero) (hf : f ∈ Icc 0 (T M))
    (ht : 0 < q * sin (y + T M) - midSlope P y * cos (y + T M)) :
    0 < q * sin (y + f) - midSlope P y * cos (y + f) := by
  have hπ : y + T M < π := lt_sub_iff_add_lt.mp (hy.2.trans (R_mem P).2)
  have hle : y + f ≤ y + T M := add_le_add_right hf.2 y
  have hx : y + f ∈ Ioo 0 π :=
    ⟨add_pos_of_pos_of_nonneg ((T_acute M).1.trans_le hy.1) hf.1, hle.trans_lt hπ⟩
  have hz : y + T M ∈ Ioo 0 π := ⟨hx.1.trans_le hle, hπ⟩
  have hp := midSlope_nonpos P ⟨hy.1, (hy.2.trans (R_mem P).2).le⟩
  rw [exitBracket_pos_iff (sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  rw [exitBracket_pos_iff (sin_pos_of_pos_of_lt_pi hz.1 hz.2)] at ht
  exact (mul_le_mul_of_nonpos_left (cot_antitone hx hz hle) hp).trans_lt ht

theorem sin_exitAngle_pos (hA : A ∈ Icc (T M) (F M)) : 0 < sin (exitAngle M A) := by
  have hf := end_acute (exitAngle_mem hA)
  exact sin_pos_of_pos_of_lt_pi hf.1 (hf.2.trans (half_lt_self pi_pos))

theorem exitAngle_range (hA : A ∈ Icc (T M) (F M)) :
    exitAngle M A ∈ Icc (exitAngle M (T M)) (T M) := by
  rw [← exitAngle_image]
  exact mem_image_of_mem _ hA

theorem sin_exitAngle_T_le (hA : A ∈ Icc (T M) (F M)) :
    sin (exitAngle M (T M)) ≤ sin (exitAngle M A) := by
  have ht := exitAngle_mem (left_mem_Icc.mpr (T_lt_F M).le)
  exact sin_le_sin_of_le_of_le_pi_div_two ((neg_nonpos.mpr pi_div_two_pos.le).trans ht.1.le)
    (end_acute (exitAngle_mem hA)).2.le (exitAngle_range hA).1

theorem UniqueSign.bracket_lower (U : UniqueSign P) (hy : y ∈ Icc (T M) (F M))
    (hq : IsMidCurvature P y q) (hf : f ∈ Icc (exitAngle M (T M)) (T M)) :
    -M.C_circ * sin (exitAngle M (T M)) / 2 <
      q * sin (y + f) - midSlope P y * cos (y + f) := by
  have ht := left_mem_Icc.mpr (T_lt_F M).le
  have hf' := Icc_subset_Icc_left (exitAngle_mem ht).1.le hf
  rcases U y hy q hq with ⟨hr, hp⟩ | hd
  · have hn := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (C_pos M)) (sin_exitAngle_pos ht)
    exact (div_neg_of_neg_of_pos hn two_pos).trans (exitBracket_pos_of_T P ⟨hy.1, hr⟩ hf' hp)
  have hπ : y + f ≤ π := (add_le_add_right hf'.2 y).trans (le_sub_iff_add_le.mp hy.2)
  have h₀ := add_nonneg ((T_acute M).1.le.trans hy.1) hf'.1
  exact hd _ (exitAngle_mem ht) (exitAngle_eq ht) f hf'
    ⟨sin_nonneg_of_nonneg_of_le_pi h₀ hπ, sin_le_one _⟩

theorem exitCurvature_pos_of_bracket (hu : |u| ≤ sin φ) (hA : A ∈ Icc (T M) (F M))
    (hb : -M.C_circ * sin (exitAngle M (T M)) / 2 <
      q * sin (y + exitAngle M A) - p * cos (y + exitAngle M A)) :
    0 < exitCurvature M φ u A y p q := by
  have hs := sin_exitAngle_pos hA
  have hc := C_pos M
  refine lt_of_lt_of_le ?_ (exitCurvature_lower hu hA y p q)
  calc
    0 ≤ sin (exitAngle M A) * (sin (exitAngle M A) - sin (exitAngle M (T M))) :=
      mul_nonneg hs.le (sub_nonneg.mpr (sin_exitAngle_T_le hA))
    _ = sin (exitAngle M A) ^ 2 + 2 * sin (exitAngle M A) / M.C_circ *
        (-M.C_circ * sin (exitAngle M (T M)) / 2) := by field_simp; ring
    _ < _ := add_lt_add_right (mul_lt_mul_of_pos_left hb (div_pos (mul_pos two_pos hs) hc)) _

theorem exitCurvature_mid_pos (U : UniqueSign P) (hu : |u| ≤ sin φ) (hA : A ∈ Icc (T M) (F M))
    (hy : y ∈ Icc (T M) (F M)) (hq : IsMidCurvature P y q) :
    0 < exitCurvature M φ u A y (midSlope P y) q :=
  exitCurvature_pos_of_bracket hu hA (U.bracket_lower P hy hq (exitAngle_range hA))

theorem exitCurvature_zero_pos (hu : |u| ≤ sin φ) (hA : A ∈ Icc (T M) (F M)) (y : ℝ) :
    0 < exitCurvature M φ u A y 0 0 := by
  simpa only [exitCurvature, zero_mul, sub_zero, mul_zero, add_zero] using
    (pow_pos (sin_exitAngle_pos hA) 2).trans_le (sin_sq_le_exitCosTerm hu hA)

theorem exitRightRatio_mid_slope_pos (U : UniqueSign P) (hu : |u| ≤ sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : y ∈ Icc (T M) (F M)) (hq : IsMidCurvature P y q) :
    0 < exitCurvature M φ u A y (midSlope P y) q / sin (y + exitAngle M A) ^ 2 :=
  div_pos (exitCurvature_mid_pos P U hu (Ioo_subset_Icc_self hA) hy hq)
    (pow_pos (exitRight_sin_pos (Ioo_subset_Icc_self hA) (middle_subset_exitRight hA hy)) _)

theorem exitRightRatio_profile_deriv_pos (U : UniqueSign P) (hu : |u| ≤ sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : y ∈ Icc (T M) P.R_zero) :
    0 < derivWithin (exitRightRatio M φ u A (midSlope P)) (Icc (T M) P.R_zero) y := by
  rw [(exitRightRatio_profile P φ u hA hy).derivWithin (uniqueDiffOn_Icc (R_mem P).1 y hy)]
  exact exitRightRatio_mid_slope_pos P U hu hA (Icc_subset_Icc_right (R_mem P).2.le hy)
    (Or.inl ⟨hy.2, rfl⟩)

theorem exitRightRatio_tail_deriv_pos (U : UniqueSign P) (hu : |u| ≤ sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : y ∈ Icc P.R_zero (F M)) :
    0 < derivWithin (exitRightRatio M φ u A (midSlope P)) (Icc P.R_zero (F M)) y := by
  rw [(exitRightRatio_tail P φ u hA hy).derivWithin (uniqueDiffOn_Icc (R_mem P).2 y hy)]
  exact exitRightRatio_mid_slope_pos P U hu hA (Icc_subset_Icc_left (R_mem P).1.le hy)
    (Or.inr ⟨hy.1, rfl⟩)

theorem exitRightRatio_zero_deriv_pos (hu : |u| ≤ sin φ) (hA : A ∈ Ioo (T M) (F M))
    (hy : y ∈ Ico (F M) (π - exitAngle M A)) :
    0 < derivWithin (exitRightRatio M φ u A (fun _ => 0)) (Ico (F M) (π - exitAngle M A)) y := by
  rw [(exitRightRatio_zero φ u hA hy).derivWithin (uniqueDiffOn_Ico _ _ y hy)]
  have hm := Ioo_subset_Icc_self hA
  exact div_pos (exitCurvature_zero_pos hu hm y)
    (pow_pos (exitRight_sin_pos hm (Ico_subset_Ico_left (T_lt_F M).le hy)) _)

private theorem strictMonoOn_of_derivWithin_pos {J : Set ℝ} {g : ℝ → ℝ} (hc : Convex ℝ J)
    (hd : ∀ z ∈ J, 0 < derivWithin g J z) : StrictMonoOn g J := by
  refine strictMonoOn_of_deriv_pos hc (fun z hz =>
    (differentiableWithinAt_of_derivWithin_ne_zero (hd z hz).ne').continuousWithinAt) ?_
  intro z hz
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]
  exact hd z (interior_subset hz)

theorem exitRightRatio_mid_strictMono (U : UniqueSign P) (hu : |u| ≤ sin φ)
    (hA : A ∈ Ioo (T M) (F M)) :
    StrictMonoOn (exitRightRatio M φ u A (midSlope P)) (Icc (T M) (F M)) :=
  strictMonoOn_Icc_glue (R_mem P).1.le (R_mem P).2.le
    (strictMonoOn_of_derivWithin_pos (convex_Icc ..)
      (fun _ => exitRightRatio_profile_deriv_pos P U hu hA))
    (strictMonoOn_of_derivWithin_pos (convex_Icc ..)
      (fun _ => exitRightRatio_tail_deriv_pos P U hu hA))

theorem exitRightRatio_zero_strictMono (hu : |u| ≤ sin φ) (hA : A ∈ Ioo (T M) (F M)) :
    StrictMonoOn (exitRightRatio M φ u A (fun _ => 0)) (Ico (F M) (π - exitAngle M A)) :=
  strictMonoOn_of_derivWithin_pos (convex_Ico ..) (fun _ => exitRightRatio_zero_deriv_pos hu hA)

theorem exitCurvature_smooth_pos (U : UniqueSign P) (hu : |u| ≤ sin φ)
    (hA : A ∈ Icc (T M) (F M)) (hy : T M < y) (hR : y ≠ P.R_zero) (hF : y ≠ F M) :
    0 < exitCurvature M φ u A y (deriv (B P) y) (deriv (deriv (B P)) y) := by
  rcases lt_or_gt_of_ne hF with hl | hr
  · have hb : deriv (B P) =ᶠ[𝓝 y] midSlope P := by
      filter_upwards [Ioo_mem_nhds hy hl] with z hz
      exact ((B_mid_hasDerivWithinAt P (Ioo_subset_Icc_self hz)).hasDerivAt
        (Icc_mem_nhds hz.1 hz.2)).deriv
    rw [hb.eq_of_nhds, hb.deriv_eq]
    apply exitCurvature_mid_pos P U hu hA ⟨hy.le, hl.le⟩
    rcases lt_or_gt_of_ne hR with h | h
    · exact Or.inl ⟨h.le, ((midSlope_hasDerivWithinAt_profile P ⟨hy.le, h.le⟩).hasDerivAt
        (Icc_mem_nhds hy h)).deriv⟩
    exact Or.inr ⟨h.le, ((midSlope_hasDerivWithinAt_tail P ⟨h.le, hl.le⟩).hasDerivAt
      (Icc_mem_nhds h hl)).deriv⟩
  have hb : deriv (B P) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hr] with z hz
    exact ((B_zero_hasDerivWithinAt P hz.le).hasDerivAt (Ici_mem_nhds hz)).deriv
  rw [hb.eq_of_nhds, hb.deriv_eq, (hasDerivAt_const y (0 : ℝ)).deriv]
  exact exitCurvature_zero_pos hu hA y

theorem exitCost_right_normalized_deriv_pos (U : UniqueSign P) (hu : |u| ≤ sin φ)
    (hA : A ∈ Icc (T M) (F M)) (hy : y ∈ Ioo (T M) (π - exitAngle M A))
    (hR : y ≠ P.R_zero) (hF : y ≠ F M) :
    0 < deriv (fun z => deriv (exitCost P φ u A) z / M.C_circ / sin (z + exitAngle M A)) y := by
  rw [(exitCost_right_normalized_hasDerivAt P φ u hA hy hR hF).deriv]
  exact div_pos (exitCurvature_smooth_pos P U hu hA hy.1 hR hF)
    (pow_pos (exitRight_sin_pos hA (Ioo_subset_Ico_self hy)) _)

end

end DelaunayDirect.MediumAngles
