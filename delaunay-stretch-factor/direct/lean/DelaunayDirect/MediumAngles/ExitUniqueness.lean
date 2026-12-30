import DelaunayDirect.MediumAngles.ExitCurvatureSign
import DelaunayDirect.MediumAngles.SaturationTail

namespace DelaunayDirect.MediumAngles

open Real Set Topology Filter

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u A x y : ℝ}

theorem midSlope_F_neg : midSlope P (F M) < 0 := by
  have h := sub_pos.mpr (R_mem P).2
  rw [midSlope_tail P (R_mem P).2.le, tailCurvature]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (VR_pos P)) (pow_pos h _)) h

private theorem exitCost_jump_of_B (φ u : ℝ) (hA : A ∈ Icc (T M) (F M)) {p q : ℝ}
    (hl : HasDerivWithinAt (B P) p (Iic y) y) (hr : HasDerivWithinAt (B P) q (Ici y) y)
    (hpq : p < q) :
    derivWithin (exitCost P φ u A) (Iic y) y < derivWithin (exitCost P φ u A) (Ici y) y := by
  rw [(exitCost_right_deriv P φ u A hl).derivWithin (uniqueDiffWithinAt_Iic _),
    (exitCost_right_deriv P φ u A hr).derivWithin (uniqueDiffWithinAt_Ici _)]
  have hc := div_pos (mul_pos two_pos (sin_exitAngle_pos hA)) (C_pos M)
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left hpq hc) _) (C_pos M)

theorem exitCost_slope_jump_T (φ u : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    derivWithin (exitCost P φ u A) (Iic (T M)) (T M) <
      derivWithin (exitCost P φ u A) (Ici (T M)) (T M) := by
  have ht := T_lt_F M
  have hd := (B_mid_hasDerivWithinAt P (left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE ht)
  refine exitCost_jump_of_B P φ u hA (B_cos_hasDerivWithinAt P le_rfl) hd ?_
  rw [midSlope_profile P (R_mem P).1.le]
  linarith only [(G_slope_jump_T P).2.2]

theorem exitCost_slope_jump_F (φ u : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    derivWithin (exitCost P φ u A) (Iic (F M)) (F M) <
      derivWithin (exitCost P φ u A) (Ici (F M)) (F M) := by
  have ht := T_lt_F M
  have hd := (B_mid_hasDerivWithinAt P (right_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE ht)
  exact exitCost_jump_of_B P φ u hA hd (B_zero_hasDerivWithinAt P le_rfl) (midSlope_F_neg P)

theorem exitCost_deriv_continuousAt_mid (φ u A : ℝ) (hy : y ∈ Ioo (T M) (F M)) :
    ContinuousAt (deriv (exitCost P φ u A)) y := by
  have hl : ContinuousOn (midSlope P) (Icc (T M) P.R_zero) :=
    fun _ hz => (midSlope_hasDerivWithinAt_profile P hz).continuousWithinAt
  have hr : ContinuousOn (midSlope P) (Icc P.R_zero (F M)) :=
    fun _ hz => (midSlope_hasDerivWithinAt_tail P hz).continuousWithinAt
  have hm := hl.union_of_isClosed hr isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (R_mem P).1.le (R_mem P).2.le] at hm
  have hc := hm.continuousAt (Icc_mem_nhds hy.1 hy.2)
  have he : deriv (exitCost P φ u A) =ᶠ[𝓝 y]
      fun z => M.C_circ * exitRightSlope M φ u A z (midSlope P z) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    have hd := exitCost_right_deriv P φ u A (B_mid_hasDerivWithinAt P (Ioo_subset_Icc_self hz))
    exact (hd.hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv
  refine ContinuousAt.congr ?_ he.symm
  unfold exitRightSlope exitCosSlope
  fun_prop

private def SlopeSignOn (g : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ J → ∀ ⦃y⦄, y ∈ J → x < y →
    0 ≤ derivWithin g (Ici x) x → 0 < derivWithin g (Iic y) y

private theorem slopeSignOn_of_ratio {J : Set ℝ} [hJ : OrdConnected J]
    {g d w : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ z ∈ J, HasDerivWithinAt g (c * d z) J z) (hw : ∀ z ∈ J, 0 < w z)
    (hm : StrictMonoOn (fun z => d z / w z) J) : SlopeSignOn g J := by
  intro x hx y hy hxy hn
  have sub := hJ.out hx hy
  have hr := (hd x hx).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hxy) sub)
  have hl := (hd y hy).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsLE hxy) sub)
  rw [hr.derivWithin (uniqueDiffWithinAt_Ici _), mul_nonneg_iff_of_pos_left hc] at hn
  rw [hl.derivWithin (uniqueDiffWithinAt_Iic _), mul_pos_iff_of_pos_left hc]
  exact (div_pos_iff_of_pos_right (hw y hy)).mp
    ((div_nonneg hn (hw x hx).le).trans_lt (hm hx hy hxy))

private theorem SlopeSignOn.union {g : ℝ → ℝ} {J K : Set ℝ} {b : ℝ}
    (hl : SlopeSignOn g J) (hr : SlopeSignOn g K) (hj : IsGreatest J b) (hk : IsLeast K b)
    (hjump : derivWithin g (Iic b) b ≤ derivWithin g (Ici b) b) : SlopeSignOn g (J ∪ K) := by
  rintro x (hx | hx) y (hy | hy) hxy hn
  · exact hl hx hy hxy hn
  · rcases (hj.2 hx).eq_or_lt with rfl | hx'
    · exact hr hk.1 hy hxy hn
    rcases (hk.2 hy).eq_or_lt with rfl | hy'
    · exact hl hx hj.1 hxy hn
    exact hr hk.1 hy hy' ((hl hx hj.1 hx' hn).le.trans hjump)
  · exact (hxy.not_ge ((hj.2 hy).trans (hk.2 hx))).elim
  · exact hr hx hy hxy hn

private theorem exitCost_slopeSignOn (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) :
    SlopeSignOn (exitCost P φ u A) (Ioo (exitAngle M A) (π - exitAngle M A)) := by
  have ha := Ioo_subset_Icc_self hA
  have hf := exitAngle_lt_T (Ioo_subset_Ico_self hA)
  have hF : F M < π - exitAngle M A := sub_lt_sub_left hf π
  have ht := T_lt_F M
  rw [← Ioc_union_Ico_eq_Ioo hf (ht.trans hF)]
  refine SlopeSignOn.union ?_ ?_ (isGreatest_Ioc hf) (isLeast_Ico (ht.trans hF))
    (exitCost_slope_jump_T P φ u ha).le
  · exact slopeSignOn_of_ratio (C_pos M)
      (d := fun z => exitCosSlope (trialHeight φ u A) (φ + A) (z - exitAngle M A))
      (w := fun z => sin (z - exitAngle M A))
      (fun _ hz => (exitCost_left_deriv P φ u A hz.2).mono Ioc_subset_Iic_self)
      (fun _ => exitLeft_sin_pos ha) (exitLeftRatio_strictMono hu ha)
  · rw [← Icc_union_Ico_eq_Ico ht.le hF]
    refine SlopeSignOn.union ?_ ?_ (isGreatest_Icc ht.le) (isLeast_Ico hF)
      (exitCost_slope_jump_F P φ u ha).le
    · exact slopeSignOn_of_ratio (C_pos M)
        (d := fun z => exitRightSlope M φ u A z (midSlope P z))
        (w := fun z => sin (z + exitAngle M A))
        (fun _ hz => exitCost_right_deriv P φ u A (B_mid_hasDerivWithinAt P hz))
        (fun _ hz => exitRight_sin_pos ha (middle_subset_exitRight hA hz))
        (exitRightRatio_mid_strictMono P U hu.le hA)
    exact slopeSignOn_of_ratio (C_pos M) (d := fun z => exitRightSlope M φ u A z 0)
      (w := fun z => sin (z + exitAngle M A))
      (fun _ hz => (exitCost_right_deriv P φ u A (B_zero_hasDerivWithinAt P hz.1)).mono
        Ico_subset_Ici_self)
      (fun _ hz => exitRight_sin_pos ha (Ico_subset_Ico_left ht.le hz))
      (exitRightRatio_zero_strictMono hu.le hA)

theorem exitCost_left_pos_of_right_nonneg (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hx : x ∈ Ioo (exitAngle M A) (π - exitAngle M A))
    (hy : y ∈ Ioo (exitAngle M A) (π - exitAngle M A)) (hxy : x < y)
    (hn : 0 ≤ derivWithin (exitCost P φ u A) (Ici x) x) :
    0 < derivWithin (exitCost P φ u A) (Iic y) y :=
  exitCost_slopeSignOn P U hu hA hx hy hxy hn

theorem B_differentiableWithinAt_sides (y : ℝ) :
    DifferentiableWithinAt ℝ (B P) (Iic y) y ∧ DifferentiableWithinAt ℝ (B P) (Ici y) y := by
  constructor
  · rcases le_or_gt y (T M) with h | h
    · exact ((B_cos_hasDerivWithinAt P h).mono (Iic_subset_Iic.mpr h)).differentiableWithinAt
    rcases le_or_gt y (F M) with k | k
    · exact ((B_mid_hasDerivWithinAt P ⟨h.le, k⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨h, k⟩)).differentiableWithinAt
    exact ((B_zero_hasDerivWithinAt P k.le).hasDerivAt (Ici_mem_nhds k)).differentiableAt
      |>.differentiableWithinAt
  rcases le_or_gt (F M) y with h | h
  · exact ((B_zero_hasDerivWithinAt P h).mono (Ici_subset_Ici.mpr h)).differentiableWithinAt
  rcases le_or_gt (T M) y with k | k
  · exact ((B_mid_hasDerivWithinAt P ⟨k, h.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨k, h⟩)).differentiableWithinAt
  exact ((B_cos_hasDerivWithinAt P k.le).hasDerivAt (Iic_mem_nhds k)).differentiableAt
    |>.differentiableWithinAt

theorem exitMinimum_deriv_signs (hA : A ∈ Icc (T M) (F M))
    (hy : y ∈ Ioo (exitAngle M A) (π - exitAngle M A))
    (he : exitCost P φ u A y = exitMinimum P φ u A) :
    derivWithin (exitCost P φ u A) (Iic y) y ≤ 0 ∧
      0 ≤ derivWithin (exitCost P φ u A) (Ici y) y := by
  have hm := exitCost_isMinOn P hA he
  obtain ⟨hl, hr⟩ := B_differentiableWithinAt_sides P y
  have dl := (exitCost_right_deriv P φ u A hl.hasDerivWithinAt).differentiableWithinAt
  have dr := (exitCost_right_deriv P φ u A hr.hasDerivWithinAt).differentiableWithinAt
  exact ⟨left_deriv_nonpos_at_min (Ioo_subset_Ioc_self hy) hm
      (dl.hasDerivWithinAt.mono Icc_subset_Iic_self),
    right_deriv_nonneg_at_min hy.2 (hm.of_subset (Icc_subset_Icc_left hy.1.le))
      dr.hasDerivWithinAt⟩

theorem exitCost_deriv_signs_unique (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hx : x ∈ Ioo (exitAngle M A) (π - exitAngle M A))
    (hy : y ∈ Ioo (exitAngle M A) (π - exitAngle M A))
    (hs : derivWithin (exitCost P φ u A) (Iic x) x ≤ 0 ∧
      0 ≤ derivWithin (exitCost P φ u A) (Ici x) x)
    (ht : derivWithin (exitCost P φ u A) (Iic y) y ≤ 0 ∧
      0 ≤ derivWithin (exitCost P φ u A) (Ici y) y) : x = y := by
  apply le_antisymm
  · exact le_of_not_gt fun h => hs.1.not_gt (exitCost_left_pos_of_right_nonneg P U hu hA hy hx h ht.2)
  exact le_of_not_gt fun h => ht.1.not_gt (exitCost_left_pos_of_right_nonneg P U hu hA hx hy h hs.2)

theorem exitMinimum_eq_iff_deriv_signs (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : y ∈ Ioo (exitAngle M A) (π - exitAngle M A)) :
    exitCost P φ u A y = exitMinimum P φ u A ↔
      derivWithin (exitCost P φ u A) (Iic y) y ≤ 0 ∧
        0 ≤ derivWithin (exitCost P φ u A) (Ici y) y := by
  have ha := Ioo_subset_Icc_self hA
  refine ⟨exitMinimum_deriv_signs P ha hy, fun hs => ?_⟩
  obtain ⟨z, hz, he⟩ := exitMinimum_attained_interior P hu hA
  rwa [exitCost_deriv_signs_unique P U hu hA hy hz hs (exitMinimum_deriv_signs P ha hz he)]

theorem exitMinimum_unique (U : UniqueSign P) (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M)) :
    ∃! y, y ∈ exitInterval M A ∧ exitCost P φ u A y = exitMinimum P φ u A := by
  have ha := Ioo_subset_Icc_self hA
  obtain ⟨y, hy, he⟩ := exitMinimum_attained_interior P hu hA
  refine ⟨y, ⟨Ioo_subset_Icc_self hy, he⟩, ?_⟩
  rintro x ⟨hx, hx'⟩
  have hi := exitMinimum_interior P hu hA hx hx'
  exact exitCost_deriv_signs_unique P U hu hA hi hy (exitMinimum_deriv_signs P ha hi hx')
    (exitMinimum_deriv_signs P ha hy he)

theorem exitL_unique (U : UniqueSign P) (hu : |u| < sin φ) (hA : A ∈ Ioo (T M) (F M)) :
    ∃! y, y ∈ exitInterval M A ∧ exitCandidate P φ u A y = exitL P φ u A := by
  simp_rw [exitCandidate_eq_exitL_iff P φ u _ (Ioo_subset_Icc_self hA)]
  exact exitMinimum_unique P U hu hA

end

end DelaunayDirect.MediumAngles
