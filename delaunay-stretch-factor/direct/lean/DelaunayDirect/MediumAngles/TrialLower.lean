import DelaunayDirect.MediumAngles.TrialEndpoint
import DelaunayDirect.MediumAngles.CentralFace
import DelaunayDirect.MediumAngles.TrialSymmetry

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u t α h : ℝ}

theorem polynomialK_trialPoint (C φ u : ℝ) (hs : sin t ≠ 0) :
    polynomialK C (trialPoint φ u t) = P_pi2 - t - C * cos t * sin φ + sin t * D φ u := by
  rw [polynomialK, priceK, trialU_trialPoint _ _ hs]
  rfl

theorem D_lt_priceI_iff (C : ℝ) (K : PhysState → ℝ) (φ u : ℝ) (hs : 0 < sin t) :
    D φ u < priceI C K (trialPoint φ u t) ↔
      polynomialK C (trialPoint φ u t) < K (trialPoint φ u t) := by
  rw [polynomialK_trialPoint _ _ _ hs.ne', priceI]
  dsimp only [trialPoint]
  rw [lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith only [h]

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem frozenX_T : frozenX M (T M) = x₀ M := by rw [frozenX, H.d_T, x₀]

theorem W_x₀_inward (ht : b M ≤ t)
    (he : kFrozen P (x₀ M) - M.C_circ * h * sin (α - x₀ M) = W P t α h) :
    0 ≤ k₀Slope M + M.C_circ * h * cos (α - x₀ M) := by
  have hx : x₀ M < F M + M.a0 := by
    rw [← H.frozenX_T, ← H.frozenX_F]
    exact H.frozenX_lt
  have hm : IsMinOn (fun x => kFrozen P x - M.C_circ * h * sin (α - x))
      (Icc (x₀ M) (F M + M.a0)) (x₀ M) :=
    fun _ hy => he.trans_le ((H.W_isLeast_frozen P ht α h).2 (mem_image_of_mem _ hy))
  have hθ := ((hasDerivWithinAt_id (x₀ M) (Ici (x₀ M))).const_sub α).sin
  apply right_deriv_nonneg_at_min hx hm
  refine ((H.kFrozen_derivative_x₀_eval P).fun_sub (hθ.const_mul (M.C_circ * h))).congr_deriv ?_
  rw [id_eq]
  ring

theorem lower_supplement_guards (ht : t ∈ Icc (b M) (π - b M))
    (hm : trialCandidate P φ u t (x₀ M) = WTrial P φ u t)
    (hsel : polynomialK M.C_circ (trialPoint φ u t) ≤ WState P (trialPoint φ u t)) :
    let h := trialHeight φ (-u) (π - t)
    let θ := φ + sin (π - t) - x₀ M
    (-k₀ M - M.C_circ * h * sin θ ≤ polynomialK M.C_circ (trialPoint φ (-u) (π - t))) ∧
      0 ≤ k₀Slope M - M.C_circ * h * cos θ := by
  have he := (trialCandidate_eq_WTrial_iff P φ u _ (central_sin_pos ht).ne').mp hm
  rw [kt, ite_eq_right (fun h => ht.1.not_gt h.1)] at he
  have hd := H.W_x₀_inward P ht.1 he
  change polynomialK _ _ ≤ W P t (φ + sin t) (trialHeight φ u t) at hsel
  rw [← he, H.kFrozen_x₀ P] at hsel
  dsimp only
  rw [← supplement_trialPoint, polynomialK_supplement, trialHeight_supplement, sin_pi_sub]
  constructor
  · linarith only [hsel]
  · linarith only [hd]

theorem fixedXLoss_lower_supplement (φ u t : ℝ) :
    let h := trialHeight φ u t
    let θ := φ + sin t - x₀ M
    fixedXLoss P φ (-u) (x₀ M) (π - t) =
      M.C_circ * sin (x₀ M - sin t) - sin t - (P_pi2 - t + k₀ M) * cos t +
        sin t * cos t * M.C_circ * h * cos θ + M.C_circ * (2 * sin (θ / 2) ^ 2) * sin φ := by
  have homc (θ : ℝ) : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
    have he := cos_two_mul_eq_one_sub (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at he
    rw [he, sub_sub_cancel]
  dsimp only
  rw [fixedXLoss_eq, H.kFrozen_x₀ P, trialHeight_supplement, sin_pi_sub, cos_pi_sub, homc]
  unfold P_pi2
  ring

theorem fixedXLoss_lower_pos (L : LeftEdgeSign M) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Icc P_pi2 (π - b M)) (hm : trialCandidate P φ u t (x₀ M) = WTrial P φ u t)
    (hsel : polynomialK M.C_circ (trialPoint φ u t) ≤ WState P (trialPoint φ u t)) :
    0 < fixedXLoss P φ u (x₀ M) t := by
  have hc : t ∈ Icc (b M) (π - b M) := ⟨(b_lt_P M).le.trans ht.1, ht.2⟩
  have hw : π - t ∈ Icc (b M) P_pi2 :=
    ⟨le_sub_comm.mp ht.2, by unfold P_pi2 at ht ⊢; linarith only [ht.1]⟩
  obtain ⟨hp, hd⟩ := H.lower_supplement_guards P hc hm hsel
  have hs : sin (π - t) ≠ 0 := (sin_pi_sub t).trans_ne (central_sin_pos hc).ne'
  rw [polynomialK_trialPoint _ _ _ hs] at hp
  have htest := L _ hw φ hφ (-u) (by rwa [abs_neg]) hp hd
  simpa only [neg_neg, sub_sub_cancel] using
    htest.trans_eq (H.fixedXLoss_lower_supplement P φ (-u) (π - t)).symm

theorem WTrial_lower_limsup_neg (L : LeftEdgeSign M) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Icc P_pi2 (π - b M)) (hm : trialCandidate P φ u t (x₀ M) = WTrial P φ u t)
    (hsel : polynomialK M.C_circ (trialPoint φ u t) ≤ WState P (trialPoint φ u t)) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) < 0 := by
  have hb := (b_lt_P M).le.trans ht.1
  have hs := central_sin_pos ⟨hb, ht.2⟩
  have hpos := H.fixedXLoss_lower_pos P L hφ hu ht hm hsel
  rw [← H.frozenX_T] at hm hpos
  have hsup := H.WTrial_fixedX_limsup_le P (left_mem_Icc.mpr (T_lt_F M).le)
    (H.d_T.trans_le hb) hs hm
  exact hsup.trans_lt (EReal.coe_neg'.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (sq_pos_of_pos hs)))

theorem WTrial_limsup_nonpos_of_selected (N : FrozenSigns P) (U : RightEdgeSign P)
    (L : LeftEdgeSign M) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Icc (b M) (π - b M))
    (hsel : polynomialK M.C_circ (trialPoint φ u t) ≤ WState P (trialPoint φ u t)) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) ≤ 0 := by
  have hT := H.T_lt_b.le.trans ht.1
  obtain ⟨x, hx, hm⟩ := (H.WTrial_isLeast P φ u hT (central_sin_pos ht)).1
  by_cases hl : x = x₀ M ∧ P_pi2 < t
  · rw [hl.1] at hm
    exact (H.WTrial_lower_limsup_neg P L hφ hu ⟨hl.2.le, ht.2⟩ hm hsel).le
  exact H.WTrial_limsup_nonpos_except_lower P N U hφ hu ⟨hT, ht.2⟩ hx hm
    (fun he => le_of_not_gt fun hp => hl ⟨he, hp⟩)

theorem WTrial_of_D_lt_I₀ (E : EndpointSigns M) (N : FrozenSigns P) (U : RightEdgeSign P)
    (L : LeftEdgeSign M) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Icc (b M) (π - b M)) (hD : D φ u < I₀ P (trialPoint φ u t)) :
    I₀ P (trialPoint φ u t) = WTrial P φ u t ∧
      limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) ≤ 0 := by
  have hk := (D_lt_priceI_iff M.C_circ (K₀ P) φ u (central_sin_pos ht)).mp hD
  have hc := K₀_central P (p := trialPoint φ u t) ht
  have hl := (H.W_lt_supplement P E ht (φ + sin t) (trialHeight φ u t)).le
  rw [hc, median, lt_max_iff] at hk
  have hmin := hk.resolve_right (not_lt_of_ge (min_le_left _ _))
  have hsel := hmin.le.trans (min_le_left _ _)
  have he : K₀ P (trialPoint φ u t) = WState P (trialPoint φ u t) :=
    hc.trans (median_eq_left hsel hl)
  refine ⟨?_, H.WTrial_limsup_nonpos_of_selected P N U L hφ hu ht hsel⟩
  rw [I₀, WTrial, priceI, priceI, he]

end CrossingSigns

end

end DelaunayDirect.MediumAngles
