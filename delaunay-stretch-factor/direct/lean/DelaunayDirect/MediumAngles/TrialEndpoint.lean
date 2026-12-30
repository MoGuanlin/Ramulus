import DelaunayDirect.MediumAngles.FrozenSign

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u t r x : ℝ}

theorem P_lt_supplement_b (M : MatchingRootBounds) : P_pi2 < π - b M := by
  have hb := b_lt_P M
  unfold P_pi2 at hb ⊢
  linarith

def fixedXLoss (φ u x t : ℝ) : ℝ :=
  rawLoss M.C_circ φ (x - sin t) + frozenS P x t +
    sin t * cos t * (frozenSlope P x + M.C_circ * trialHeight φ u t * cos (φ + sin t - x))

theorem fixedXLoss_eq (φ u x t : ℝ) :
    fixedXLoss P φ u x t =
      M.C_circ * sin (x - sin t) - sin t + (t - P_pi2 + kFrozen P x) * cos t +
        sin t * cos t * M.C_circ * trialHeight φ u t * cos (φ + sin t - x) +
        M.C_circ * (1 - cos (φ + sin t - x)) * sin φ := by
  rw [fixedXLoss, rawLoss, frozenS, frozenSExpr, show φ - (x - sin t) = φ + sin t - x by ring]
  ring

theorem tiltI_fixedX_hasDerivAt (φ u x : ℝ) (hs : sin t ≠ 0) :
    HasDerivAt (fun w => tiltI M.C_circ φ u (φ + sin w - x) w (kFrozen P x))
      (-fixedXLoss P φ u x t / sin t ^ 2) t := by
  have hh := (trialHeight_hasDerivAt φ u t).differentiableAt.hasDerivAt
  have hθ := (((hasDerivAt_sin t).const_add φ).sub_const x).sin
  have hk := ((hh.const_mul M.C_circ).fun_mul hθ).const_sub (kFrozen P x)
  have hn := (((hasDerivAt_id' t).sub_const P_pi2).fun_add hk).fun_add
    (((hasDerivAt_cos t).const_mul M.C_circ).mul_const (sin φ))
  refine (hn.fun_div (hasDerivAt_sin t) hs).congr_deriv ?_
  apply congrArg (· / sin t ^ 2)
  have hsin : sin (x - sin t) = sin φ * cos (φ + sin t - x) - cos φ * sin (φ + sin t - x) := by
    rw [← sin_sub]
    congr 1
    ring
  rw [fixedXLoss_eq, hsin]
  linarith only [congrArg (fun z => M.C_circ * z * sin (φ + sin t - x)) (trialHeight_identity φ u t),
    congrArg (fun z => M.C_circ * z * sin φ) (sin_sq_add_cos_sq t)]

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem frozenX_persists (hr : r ∈ Icc (T M) (F M)) (hd : d M r ≤ t) :
    frozenX M r ∈ trialX M t ∧ kt P t (frozenX M r) = kFrozen P (frozenX M r) := by
  have ht := (H.d_mem hr).1.trans hd
  have hx := H.clippedX_mem_trialX ht hr
  have hk := H.kt_clippedX P ht hr
  rw [clippedX, dStar, min_eq_right hd] at hx hk
  exact ⟨hx, hk.trans (H.kFrozen_eq P hr).symm⟩

theorem trialCandidate_fixedX_right (φ u : ℝ) (hr : r ∈ Icc (T M) (F M))
    (hd : d M r ≤ t) (hs : sin t ≠ 0) :
    HasDerivWithinAt (fun w => trialCandidate P φ u w (frozenX M r))
      (-fixedXLoss P φ u (frozenX M r) t / sin t ^ 2) (Ioi t) t := by
  have he (w : ℝ) (hw : t ≤ w) :
      trialCandidate P φ u w (frozenX M r) =
        tiltI M.C_circ φ u (φ + sin w - frozenX M r) w (kFrozen P (frozenX M r)) := by
    rw [trialCandidate, (H.frozenX_persists P hr (hd.trans hw)).2]
  exact (tiltI_fixedX_hasDerivAt P φ u _ hs).hasDerivWithinAt.congr
    (fun w hw => he w (le_of_lt hw)) (he t le_rfl)

theorem trialCandidate_fixedX_change (φ u : ℝ) (hr : r ∈ Icc (T M) (F M))
    (hd : d M r ≤ t) (hs : sin t ≠ 0) :
    let x := frozenX M r
    (-(sin t ^ 2)) * derivWithin (fun w => trialCandidate P φ u w x) (Ioi t) t -
      (rawLoss M.C_circ φ (x - sin t) + frozenS P x t) =
        sin t * cos t * (frozenSlope P x + M.C_circ * trialHeight φ u t * cos (φ + sin t - x)) := by
  dsimp only
  rw [(H.trialCandidate_fixedX_right P φ u hr hd hs).derivWithin (uniqueDiffWithinAt_Ioi t),
    neg_div, neg_mul_neg, mul_div_cancel₀ _ (pow_ne_zero _ hs), fixedXLoss, add_sub_cancel_left]

theorem WTrial_fixedX_limsup_le (hr : r ∈ Icc (T M) (F M)) (hd : d M r ≤ t)
    (hs : 0 < sin t) (hm : trialCandidate P φ u t (frozenX M r) = WTrial P φ u t) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) ≤
      (-fixedXLoss P φ u (frozenX M r) t / sin t ^ 2 : ℝ) := by
  refine H.WTrial_limsup_le P φ u ((H.d_mem hr).1.trans hd) hs (X := fun _ => frozenX M r)
    hm ?_ (H.trialCandidate_fixedX_right P φ u hr hd hs.ne')
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (H.frozenX_persists P hr (hd.trans (le_of_lt hw))).1

theorem frozenX_F : frozenX M (F M) = F M + M.a0 := by
  rw [frozenX, H.d_fixed H.r₁_mem.2.le, sin_T]

theorem upper_persists (ht : T M ≤ t) :
    F M + M.a0 ∈ trialX M t ∧ kt P t (F M + M.a0) = kFrozen P (F M + M.a0) := by
  rw [← H.frozenX_F]
  exact H.frozenX_persists P (right_mem_Icc.mpr (T_lt_F M).le)
    ((H.d_fixed H.r₁_mem.2.le).trans_le ht)

theorem rightEdge_pos (U : RightEdgeSign P) (ht : t ∈ Icc (T M) P_pi2) :
    0 < frozenS P (F M + M.a0) t + sin t * cos t * (frozenSlope P (F M + M.a0) - M.C_circ) := by
  have hF := right_mem_Icc.mpr (T_lt_F M).le
  rw [← H.frozenX_F, frozenS, H.kFrozen_eq P hF, H.frozenSlope_eq P hF, frozenX,
    H.d_fixed H.r₁_mem.2.le]
  exact U t ht

theorem fixedXLoss_upper_pos (U : RightEdgeSign P) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Icc (T M) P_pi2) : 0 < fixedXLoss P φ u (F M + M.a0) t := by
  have hs := trial_sin_pos ⟨ht.1, ht.2.trans (P_lt_supplement_b M).le⟩
  have ht₀ : 0 ≤ t := le_trans (by linarith [(T_bounds M).1]) ht.1
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
    ((neg_nonpos.mpr pi_div_two_pos.le).trans ht₀) ht.2
  have bound (θ : ℝ) : -M.C_circ ≤ M.C_circ * trialHeight φ u t * cos θ := by
    have h : |trialHeight φ u t * cos θ| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_trialHeight_le hu hs.le)).trans
        (abs_cos_le_one _)
    simpa only [mul_neg_one, mul_assoc] using
      mul_le_mul_of_nonneg_left (abs_le.mp h).1 (C_pos M).le
  rw [fixedXLoss, add_assoc]
  refine add_pos_of_nonneg_of_pos (rawLoss_nonneg (C_pos M).le hφ _)
    ((H.rightEdge_pos P U ht).trans_le ?_)
  rw [sub_eq_add_neg]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (bound _) _)
    (mul_nonneg hs.le hc)) _

theorem WTrial_upper_limsup_neg (U : RightEdgeSign P) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Icc (T M) P_pi2) (hm : trialCandidate P φ u t (F M + M.a0) = WTrial P φ u t) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) < 0 := by
  have hs := trial_sin_pos ⟨ht.1, ht.2.trans (P_lt_supplement_b M).le⟩
  rw [← H.frozenX_F] at hm
  have hb := H.WTrial_fixedX_limsup_le P (right_mem_Icc.mpr (T_lt_F M).le)
    ((H.d_fixed H.r₁_mem.2.le).trans_le ht.1) hs hm
  rw [H.frozenX_F] at hb
  exact hb.trans_lt (EReal.coe_neg'.mpr (div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (H.fixedXLoss_upper_pos P U hφ hu ht)) (sq_pos_of_pos hs)))

theorem WTrial_limsup_nonpos_P (N : FrozenSigns P) (hφ : φ ∈ Icc 0 π)
    (hx : x ∈ trialX M P_pi2) (hm : trialCandidate P φ u P_pi2 x = WTrial P φ u P_pi2) :
    limsup (fun w => (slope (WTrial P φ u) P_pi2 w : EReal)) (𝓝[>] P_pi2) ≤ 0 := by
  rw [trialX, min_eq_right (b_lt_P M).le, ← H.frozenX_image] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have hd := (H.d_mem hr).2.trans (b_lt_P M).le
  have hs : 0 < sin P_pi2 := by simp [P_pi2]
  refine (H.WTrial_fixedX_limsup_le P hr hd hs hm).trans (EReal.coe_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) (sq_nonneg _)))
  rw [fixedXLoss, show cos P_pi2 = 0 from cos_pi_div_two, mul_zero, zero_mul, add_zero]
  exact add_nonneg (rawLoss_nonneg (C_pos M).le hφ _)
    (H.frozenS_nonneg P N hr ⟨hd, (P_lt_supplement_b M).le⟩)

theorem WTrial_limsup_nonpos_except_lower (N : FrozenSigns P) (U : RightEdgeSign P)
    (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) (ht : t ∈ Icc (T M) (π - b M))
    (hx : x ∈ trialX M t) (hm : trialCandidate P φ u t x = WTrial P φ u t)
    (hl : x = T M + sin (b M) → t ≤ P_pi2) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) ≤ 0 := by
  by_cases hp : t = P_pi2
  · subst t
    exact H.WTrial_limsup_nonpos_P P N hφ hx hm
  by_cases he : x = F M + M.a0 ∧ t < P_pi2
  · rw [he.1] at hm
    exact (H.WTrial_upper_limsup_neg P U hφ hu ⟨ht.1, he.2.le⟩ hm).le
  exact H.WTrial_tilt_limsup_nonpos P N hφ ht hx hm
    (fun h => le_of_not_gt fun ht' => he ⟨h, ht'⟩) (fun h => (hl h).lt_of_ne hp)

theorem WTrial_limsup_nonpos_le_P (N : FrozenSigns P) (U : RightEdgeSign P)
    (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) (ht : t ∈ Icc (T M) P_pi2) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) ≤ 0 := by
  have ht' : t ∈ Icc (T M) (π - b M) := ⟨ht.1, ht.2.trans (P_lt_supplement_b M).le⟩
  obtain ⟨x, hx, hm⟩ := (H.WTrial_isLeast P φ u ht.1 (trial_sin_pos ht')).1
  exact H.WTrial_limsup_nonpos_except_lower P N U hφ hu ht' hx hm (fun _ => ht.2)

end CrossingSigns

end

end DelaunayDirect.MediumAngles
