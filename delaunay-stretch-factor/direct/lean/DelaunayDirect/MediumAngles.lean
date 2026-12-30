import DelaunayDirect.Interfaces
import DelaunayDirect.MediumAngles.CorrectedFace
import DelaunayDirect.MediumAngles.ExitFace
import DelaunayDirect.MediumAngles.CutClipBound
import DelaunayDirect.MediumAngles.StripBound
import DelaunayDirect.MediumAngles.ProfileEndpoint
import DelaunayDirect.MediumAngles.ProfileGrid

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p q : PhysState}

namespace CrossingSigns

theorem frozenEndpoint_bounds (H : CrossingSigns M) :
    kFrozen P (x₀ M) ∈ Ioo (-0.00043) (-0.00023) ∧
    derivWithin (kFrozen P) (Ici (x₀ M)) (x₀ M) ∈ Ioo 0.1413 0.1415 := by
  rw [H.kFrozen_x₀ P, (H.kFrozen_derivative_x₀_eval P).derivWithin (uniqueDiffWithinAt_Ici _)]
  exact ⟨k₀_bounds M, k₀Slope_bounds M⟩

variable (H : CrossingSigns M) (E : EndpointSigns M) (S : CentralSigns P)
include H E S

theorem fullK₀_face_le (hf : ClosedFace p q) (he : 0 ≤ p.e * q.e) :
    fullK₀ P q ≤ fullK₀ P p :=
  (H.K₀_matchesEnds P).signed_face_le (H.K₀_face_mono P E S) hf he

theorem fullK₀_trial_le (N : FrozenSigns P) (U : RightEdgeSign P) (L : LeftEdgeSign M)
    (hf : ClosedTrial p q) :
    priceI M.C_circ (fullK₀ P) q ≤ priceI M.C_circ (fullK₀ P) p :=
  (H.K₀_matchesEnds P).signed_trial_le
    (fun _ hφ _ hu => H.I₀_trial_antitone P E S N U L hφ hu) hf

theorem fullK₀_continuous {X : Type*} [TopologicalSpace X] {p : X → PhysState}
    (hφ : Continuous (fun x => (p x).φ)) (ht : Continuous (fun x => (p x).t))
    (he : Continuous (fun x => (p x).e)) (hh : Continuous (fun x => (p x).h))
    (hc : ∀ x, (p x).IsClosedPriced) : Continuous (fun x => fullK₀ P (p x)) :=
  (H.K₀_matchesEnds P).signed_continuous (p := p) (H.K₀_continuous P E S) hφ ht he hh hc

theorem fullK₀_continuousOn {X : Type*} [TopologicalSpace X] {p : X → PhysState} {s : Set X}
    (hφ : ContinuousOn (fun x => (p x).φ) s) (ht : ContinuousOn (fun x => (p x).t) s)
    (he : ContinuousOn (fun x => (p x).e) s) (hh : ContinuousOn (fun x => (p x).h) s)
    (hc : ∀ x ∈ s, (p x).IsClosedPriced) : ContinuousOn (fun x => fullK₀ P (p x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact H.fullK₀_continuous P E S (p := s.domRestrict p)
    hφ.domRestrict ht.domRestrict he.domRestrict hh.domRestrict (fun x => hc x x.property)

end CrossingSigns

variable {x s A r : ℝ}

theorem saturationTrial_lt_tail (Q : TightSign P) (hx : x ∈ Ico P.R_zero (F M))
    (hs : s ∈ Icc (T M) saturationCap) : saturationTrial P x s < B P x :=
  saturationTrial_lt_tail_of_lt_R P hx (Icc_subset_Icc_left (T_acute M).1.le hs)
    (saturationTrial_lt_R P Q hs)

theorem saturationTrial_le_tail (Q : TightSign P) (hx : x ∈ Icc P.R_zero (F M))
    (hs : s ∈ Icc (T M) saturationCap) : saturationTrial P x s ≤ B P x := by
  rcases hx.2.eq_or_lt with h | h
  · rw [saturationTrial_zero_of_F_le P h.ge (Icc_subset_Icc_left (T_acute M).1.le hs),
      B_zero P h.ge]
  exact (saturationTrial_lt_tail P Q ⟨hx.1, h⟩ hs).le

theorem saturationTrial_le (O : OutsideSign P) (Q : TightSign P)
    (hx : x ∈ Icc (T M) (F M)) (hs : s ∈ Icc (T M) saturationCap) :
    saturationTrial P x s ≤ B P x := by
  rcases le_total x P.R_zero with h | h
  · exact saturationTrial_le_profile P O Q ⟨hx.1, h⟩ hs
  exact saturationTrial_le_tail P Q ⟨h, hx.2⟩ hs

theorem exitGap (O : OutsideSign P) (Q : TightSign P) (C : CutSign P)
    (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M)) :
    exitRatio M A * G P (exitCoord M A r) ≤ B P r :=
  exitGap_of_saturation P C (fun _ hx _ hs => saturationTrial_le P O Q hx hs) hA hr

theorem exitGap_eq_iff (O : OutsideSign P) (Q : TightSign P) (C : CutSign P)
    (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M)) :
    exitRatio M A * G P (exitCoord M A r) = B P r ↔ r = F M := by
  rcases le_total saturationCap A with h | h
  · exact exitGap_large_eq_iff P C ⟨h, hA.2⟩ hr
  have hs : A ∈ Icc (T M) saturationCap := ⟨hA.1, h⟩
  constructor
  · rw [← saturationTrial_eq_exit P r hs]
    intro he
    refine hr.2.eq_or_lt.resolve_right fun hF => ?_
    rcases le_total r P.R_zero with hR | hR
    · exact (saturationTrial_lt_profile P O Q ⟨hr.1, hR⟩ hs).ne he
    exact (saturationTrial_lt_tail P Q ⟨hR, hF⟩ hs).ne he
  rintro rfl
  rw [G_zero P (exitCoord_F_lt_T hA).le, mul_zero, B_zero P le_rfl]

section LowerCut

variable {φ u : ℝ} (H : CrossingSigns M)

namespace CrossingSigns

include H

theorem tiltI_T_eq_I₀_iff (φ u r : ℝ) :
    tiltI M.C_circ φ u (φ - r) (T M) (k P r (T M)) = I₀ P (trialPoint φ u (T M)) ↔
      endCost P φ (T M) (trialHeight φ u (T M)) r = KEnd P φ (T M) (trialHeight φ u (T M)) := by
  have hs := (middle_sin_pos (left_mem_Icc.mpr (T_lt_F M).le)).ne'
  rw [I₀, priceI, H.K₀_T P (p := trialPoint φ u (T M)) rfl rfl]
  simp only [trialPoint, tiltI, endCost, div_left_inj₀ hs, add_left_inj, add_right_inj]

theorem I₀_T_isLeast (φ u : ℝ) :
    IsLeast ((fun r => tiltI M.C_circ φ u (φ - r) (T M) (k P r (T M))) '' Icc (T M) (F M))
      (I₀ P (trialPoint φ u (T M))) := by
  have hm := KEnd_isLeast P φ (trialHeight φ u (T M)) (T_acute M).2.le
  obtain ⟨r, hr, he⟩ := hm.1
  refine ⟨⟨r, hr, (H.tiltI_T_eq_I₀_iff P φ u r).mpr he⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [I₀, priceI, H.K₀_T P (p := trialPoint φ u (T M)) rfl rfl]
  exact div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add_right (hm.2 (mem_image_of_mem _ hy)) _) _)
    (middle_sin_pos (left_mem_Icc.mpr (T_lt_F M).le)).le

theorem I₀_T_eq_raw_of_min
    (hm : endCost P φ (T M) (trialHeight φ u (T M)) r = KEnd P φ (T M) (trialHeight φ u (T M))) :
    I₀ P (trialPoint φ u (T M)) =
      1 - M.C_circ * cos r + 2 * B P r + rawLoss M.C_circ φ r * cot (T M) -
        M.C_circ * u * sin (φ - r) := by
  rw [← (H.tiltI_T_eq_I₀_iff P φ u r).mpr hm]
  exact tiltI_raw P φ u r (middle_sin_pos (left_mem_Icc.mpr (T_lt_F M).le)).ne'

end CrossingSigns

theorem clipped_exitCandidate_add_gap_le_tiltI_T (hA : A ∈ Icc (T M) (F M))
    (hr : r ∈ Icc (T M) (F M)) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    exitCandidate P φ u A (max (exitCoord M A r) (exitAngle M A)) +
      2 * (B P r - exitRatio M A * G P (exitCoord M A r)) ≤
        tiltI M.C_circ φ u (φ - r) (T M) (k P r (T M)) := by
  have hd := tiltI_sub_clipped_exitCandidate_ge P hA hr hφ hu
  rw [mul_comm 2 (sin A), mul_assoc, mul_le_mul_iff_right₀ (middle_sin_pos hA),
    le_sub_iff_add_le, add_comm] at hd
  exact hd

theorem exitL_le_clipped_exitCandidate (φ u : ℝ) (hA : A ∈ Icc (T M) (F M))
    (hr : r ∈ Icc (T M) (F M)) :
    exitL P φ u A ≤ exitCandidate P φ u A (max (exitCoord M A r) (exitAngle M A)) :=
  (exitL_isLeast P φ u hA).2 (mem_image_of_mem _ (max_exitCoord_mem hA hr))

theorem exitL_add_gap_le_tiltI_T (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc (T M) (F M))
    (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    exitL P φ u A + 2 * (B P r - exitRatio M A * G P (exitCoord M A r)) ≤
      tiltI M.C_circ φ u (φ - r) (T M) (k P r (T M)) :=
  (add_le_add_left (exitL_le_clipped_exitCandidate P φ u hA hr) _).trans
    (clipped_exitCandidate_add_gap_le_tiltI_T P hA hr hφ hu)

variable (O : OutsideSign P) (Q : TightSign P) (C : CutSign P)
include O Q C

theorem clipped_exitCandidate_le_tiltI_T (hA : A ∈ Icc (T M) (F M))
    (hr : r ∈ Icc (T M) (F M)) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    exitCandidate P φ u A (max (exitCoord M A r) (exitAngle M A)) ≤
      tiltI M.C_circ φ u (φ - r) (T M) (k P r (T M)) :=
  (le_add_of_nonneg_right (mul_nonneg two_pos.le (sub_nonneg.mpr (exitGap P O Q C hA hr)))).trans
    (clipped_exitCandidate_add_gap_le_tiltI_T P hA hr hφ hu)

namespace CrossingSigns

include H

theorem exitL_le_I₀_T (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    ∀ A ∈ Icc (T M) (F M), exitL P φ u A ≤ I₀ P (trialPoint φ u (T M)) := by
  obtain ⟨r, hr, he⟩ := (H.I₀_T_isLeast P φ u).1
  intro A hA
  exact (exitL_le_clipped_exitCandidate P φ u hA hr).trans
    ((clipped_exitCandidate_le_tiltI_T P O Q C hA hr hφ hu).trans_eq he)

theorem lowerExit_T_le_I₀ (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    lowerExit P φ u (T M) ≤ I₀ P (trialPoint φ u (T M)) := by
  obtain ⟨A, hA, he⟩ := (lowerExit_isGreatest P φ u (left_mem_Icc.mpr (T_lt_F M).le)).1
  exact he.ge.trans (H.exitL_le_I₀_T P O Q C hφ hu A hA)

theorem lowerExit_T_le_I₀_of_closed (hp : p.IsClosedPriced) (he : p.e = sin p.t)
    (ht : p.t = T M) : lowerExit P p.φ (trialU p) p.t ≤ I₀ P p := by
  have hc := ((closedPriced_iff p).mp hp).1
  have hs : 0 < sin p.t := middle_sin_pos ⟨ht.ge, ht.trans_le (T_lt_F M).le⟩
  have h := H.lowerExit_T_le_I₀ P O Q C hc.1 (abs_trialU_le hc hs)
  rwa [← ht, trialPoint_eq he hs.ne'] at h

theorem exitL_eq_I₀_T_minimizers (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (hA : A ∈ Icc (T M) (F M)) (he : exitL P φ u A = I₀ P (trialPoint φ u (T M)))
    (hr : r ∈ Icc (T M) (F M))
    (hm : endCost P φ (T M) (trialHeight φ u (T M)) r = KEnd P φ (T M) (trialHeight φ u (T M))) :
    r = F M ∧ exitCost P φ u A (exitAngle M A) = exitMinimum P φ u A := by
  have ht := ((H.tiltI_T_eq_I₀_iff P φ u r).mpr hm).trans he.symm
  have hd := (exitL_add_gap_le_tiltI_T P hA hr hφ hu).trans_eq ht
  have hrF := (exitGap_eq_iff P O Q C hA hr).mp
    (le_antisymm (exitGap P O Q C hA hr) (by linarith only [hd]))
  have hy : exitCoord M A r ≤ exitAngle M A := by
    rw [exitCoord_eq_sub, hrF, F]
    linarith only [hA.1]
  have hmin := le_antisymm ((clipped_exitCandidate_le_tiltI_T P O Q C hA hr hφ hu).trans_eq ht)
    (exitL_le_clipped_exitCandidate P φ u hA hr)
  rw [max_eq_right hy] at hmin
  exact ⟨hrF, (exitCandidate_eq_exitL_iff P φ u _ hA).mp hmin⟩

theorem lowerExit_T_lt_I₀_of_min_lt_F (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (hr : r ∈ Ico (T M) (F M))
    (hm : endCost P φ (T M) (trialHeight φ u (T M)) r = KEnd P φ (T M) (trialHeight φ u (T M))) :
    lowerExit P φ u (T M) < I₀ P (trialPoint φ u (T M)) := by
  refine (H.lowerExit_T_le_I₀ P O Q C hφ hu).lt_of_ne fun he => ?_
  obtain ⟨A, hA, ha⟩ := (lowerExit_isGreatest P φ u (left_mem_Icc.mpr (T_lt_F M).le)).1
  exact hr.2.ne (H.exitL_eq_I₀_T_minimizers P O Q C hφ hu hA (ha.trans he)
    (Ico_subset_Icc_self hr) hm).1

end CrossingSigns

end LowerCut

theorem k_T_T : k P (T M) (T M) = 0 := by
  rw [k_of_le_T P le_rfl, sub_self, sin_zero, mul_zero, sub_zero, sin_T,
    sub_sub, T_add_a, sub_self]

theorem exitL_F_le_exitCandidate_T (φ u : ℝ) :
    exitL P φ u (F M) ≤ exitCandidate P φ u (F M) (T M) := by
  have hy : T M ∈ exitInterval M (F M) := by
    rw [exitInterval, exitAngle_F]
    exact left_mem_Icc.mpr (T_lt_F M).le
  exact (exitL_isLeast P φ u (right_mem_Icc.mpr (T_lt_F M).le)).2 (mem_image_of_mem _ hy)

theorem exitCandidate_F_add_tiltI_T (φ u : ℝ) :
    exitCandidate P φ u (F M) (T M) +
      tiltI M.C_circ φ (-u) (φ - T M) (T M) (k P (T M) (T M)) = 0 := by
  have hψ : exitOrientation M φ (F M) - T M = -(φ - T M) := by
    rw [exitOrientation, exitAngle_F, F]
    ring
  have hh := trialHeight_supplement φ (-u) (T M)
  rw [neg_neg] at hh
  rw [exitCandidate, exitCost, exitAngle_F, tiltI, k_T_T, hψ, sin_neg,
    F, hh, cos_pi_sub, sin_pi_sub, P_pi2]
  ring

theorem I₀_trialPoint_F (φ u : ℝ) :
    I₀ P (trialPoint φ u (F M)) = -I₀ P (trialPoint φ (-u) (T M)) := by
  rw [← I₀_supplement P, supplement_trialPoint, neg_neg]
  rfl

theorem cut_mem_middle {t : ℝ} (ht : t = T M ∨ t = F M) : t ∈ Icc (T M) (F M) := by
  rcases ht with rfl | rfl
  · exact left_mem_Icc.mpr (T_lt_F M).le
  exact right_mem_Icc.mpr (T_lt_F M).le

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem exitCandidate_F_le_I₀ (φ u : ℝ) :
    exitCandidate P φ u (F M) (T M) ≤ I₀ P (trialPoint φ u (F M)) := by
  rw [add_eq_zero_iff_eq_neg.mp (exitCandidate_F_add_tiltI_T P φ u),
    I₀_trialPoint_F, neg_le_neg_iff]
  exact (H.I₀_T_isLeast P φ (-u)).2 (mem_image_of_mem _ (left_mem_Icc.mpr (T_lt_F M).le))

theorem exitL_F_le_I₀ (φ u : ℝ) :
    exitL P φ u (F M) ≤ I₀ P (trialPoint φ u (F M)) :=
  (exitL_F_le_exitCandidate_T P φ u).trans (H.exitCandidate_F_le_I₀ P φ u)

theorem exitL_F_eq_I₀_iff (φ u : ℝ) :
    exitL P φ u (F M) = I₀ P (trialPoint φ u (F M)) ↔
      exitCost P φ u (F M) (T M) = exitMinimum P φ u (F M) ∧
      endCost P φ (T M) (trialHeight φ (-u) (T M)) (T M) =
        KEnd P φ (T M) (trialHeight φ (-u) (T M)) := by
  have hs := add_eq_zero_iff_eq_neg.mp (exitCandidate_F_add_tiltI_T P φ u)
  rw [← exitCandidate_eq_exitL_iff P φ u _ (right_mem_Icc.mpr (T_lt_F M).le),
    ← H.tiltI_T_eq_I₀_iff P]
  constructor
  · intro he
    have hy := le_antisymm ((H.exitCandidate_F_le_I₀ P φ u).trans_eq he.symm)
      (exitL_F_le_exitCandidate_T P φ u)
    refine ⟨hy, neg_injective ?_⟩
    rw [← hs, hy, he, I₀_trialPoint_F]
  rintro ⟨hy, hr⟩
  rw [← hy, hs, hr, I₀_trialPoint_F]

theorem lowerExit_F_le_I₀ (φ u : ℝ) :
    lowerExit P φ u (F M) ≤ I₀ P (trialPoint φ u (F M)) := by
  rw [lowerExit_F]
  exact H.exitL_F_le_I₀ P φ u

theorem I₀_T_le_upperExit (φ u : ℝ) :
    I₀ P (trialPoint φ u (T M)) ≤ upperExit P φ u (T M) :=
  (I₀_le_upperExit_iff P φ u _).mpr (H.lowerExit_F_le_I₀ P φ (-u))

variable (O : OutsideSign P) (Q : TightSign P) (C : CutSign P) {φ u t : ℝ}
include O Q C

theorem I₀_F_le_upperExit (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    I₀ P (trialPoint φ u (F M)) ≤ upperExit P φ u (F M) := by
  rw [I₀_le_upperExit_iff, F, sub_sub_cancel]
  exact H.lowerExit_T_le_I₀ P O Q C hφ ((abs_neg u).trans_le hu)

theorem I₀_mem_exit_bounds_of_cut (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t = T M ∨ t = F M) :
    I₀ P (trialPoint φ u t) ∈ Icc (lowerExit P φ u t) (upperExit P φ u t) := by
  rcases ht with rfl | rfl
  · exact ⟨H.lowerExit_T_le_I₀ P O Q C hφ hu, H.I₀_T_le_upperExit P φ u⟩
  exact ⟨H.lowerExit_F_le_I₀ P φ u, H.I₀_F_le_upperExit P O Q C hφ hu⟩

theorem correctedI_eq_I₀_of_cut (hp : p.IsClosedPriced) (he : p.e = sin p.t)
    (ht : p.t = T M ∨ p.t = F M) : correctedI P p = I₀ P p := by
  have hc := ((closedPriced_iff p).mp hp).1
  have hs := middle_sin_pos (cut_mem_middle ht)
  have h := H.I₀_mem_exit_bounds_of_cut P O Q C hc.1 (abs_trialU_le hc hs) ht
  apply correctedI_eq_I₀_of_mem
  rwa [trialPoint_eq he hs.ne'] at h

theorem correctedK_eq_K₀_of_cut (hp : p.IsClosedPriced) (he : p.e = sin p.t)
    (ht : p.t = T M ∨ p.t = F M) : correctedK P p = K₀ P p :=
  (correctedK_eq_K₀_iff P (cut_mem_middle ht)).mpr (H.correctedI_eq_I₀_of_cut P O Q C hp he ht)

theorem correctedK_matchesEnds : MatchesEnds P (correctedK P) :=
  (H.K₀_matchesEnds P).congr (fun hp he ht => H.correctedK_eq_K₀_of_cut P O Q C hp he ht)

theorem signed_correctedK_eq_signed_K₀_of_cut (hp : p.IsClosedPriced)
    (ht : p.t = T M ∨ p.t = F M) :
    signedPrice M.C_circ (correctedK P) p = signedPrice M.C_circ (K₀ P) p := by
  have hm := cut_mem_middle ht
  rw [← (H.correctedK_matchesEnds P O Q C).signed_middle hp hm,
    ← (H.K₀_matchesEnds P).signed_middle hp hm]
  rcases ht with ht | ht
  · rw [signed_withEnds_lower P ht.le, signed_withEnds_lower P ht.le]
  rw [signed_withEnds_upper P ht.ge, signed_withEnds_upper P ht.ge]

theorem fullK_middle (hp : p.IsClosedPriced) (ht : p.t ∈ Icc (T M) (F M)) :
    fullK P p = signedPrice M.C_circ (correctedK P) p :=
  (H.correctedK_matchesEnds P O Q C).signed_middle hp ht

theorem priceI_fullK_trialPoint (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Icc (T M) (F M)) :
    priceI M.C_circ (fullK P) (trialPoint φ u t) =
      median (lowerExit P φ u t) (I₀ P (trialPoint φ u t)) (upperExit P φ u t) := by
  have hp := trialPoint_closed hφ hu (Ioo_subset_Icc_self (middle_subset_open M ht))
  rw [← correctedI_trialPoint P φ u ht, ← priceI_correctedK P (p := trialPoint φ u t) ht,
    priceI, priceI, fullK, signed_withEnds_nonneg P hp (middle_sin_pos ht).le,
    (H.correctedK_matchesEnds P O Q C).middle hp rfl ht]

variable (E : EndpointSigns M) (S : CentralSigns P)
include E S

theorem fullK_continuous {X : Type*} [TopologicalSpace X] {p : X → PhysState}
    (hφ : Continuous (fun x => (p x).φ)) (ht : Continuous (fun x => (p x).t))
    (he : Continuous (fun x => (p x).e)) (hh : Continuous (fun x => (p x).h))
    (hc : ∀ x, (p x).IsClosedPriced) : Continuous (fun x => fullK P (p x)) :=
  (H.correctedK_matchesEnds P O Q C).signed_continuous (p := p)
    (H.correctedK_continuous P E S) hφ ht he hh hc

theorem fullK_continuousOn {X : Type*} [TopologicalSpace X] {p : X → PhysState} {s : Set X}
    (hφ : ContinuousOn (fun x => (p x).φ) s) (ht : ContinuousOn (fun x => (p x).t) s)
    (he : ContinuousOn (fun x => (p x).e) s) (hh : ContinuousOn (fun x => (p x).h) s)
    (hc : ∀ x ∈ s, (p x).IsClosedPriced) : ContinuousOn (fun x => fullK P (p x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact H.fullK_continuous P O Q C E S (p := s.domRestrict p)
    hφ.domRestrict ht.domRestrict he.domRestrict hh.domRestrict (fun x => hc x x.property)

variable (N : FrozenSigns P) (U : RightEdgeSign P) (L : LeftEdgeSign M)
include N U L

theorem fullK_trial_le (hf : ClosedTrial p q) :
    priceI M.C_circ (fullK P) q ≤ priceI M.C_circ (fullK P) p :=
  (H.correctedK_matchesEnds P O Q C).signed_trial_le
    (fun _ hφ _ hu => H.priceI_correctedK_trial_antitone P E S N U L hφ hu) hf

theorem fullK_trial_mono (w w' : ℝ) (p q : PhysState) (hp : p.IsSaturated)
    (hq : q.IsSaturated) (hf : IsTrialStep w w' p q) :
    priceI M.C_circ (fullK P) q ≤ priceI M.C_circ (fullK P) p :=
  H.fullK_trial_le P O Q C E S N U L (closedTrial_of_step hp hq hf)

end CrossingSigns

namespace CrossingSigns

open Filter Topology

variable (H : CrossingSigns M) (E : EndpointSigns M) (S : CentralSigns P)
  (N : FrozenSigns P) (U : RightEdgeSign P) (L : LeftEdgeSign M)
  {φ u α h t y : ℝ}
include H E S N U L

theorem exitL_F_le_I₀_of_middle (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (ht : t ∈ Icc (T M) (F M)) :
    exitL P φ u (F M) ≤ I₀ P (trialPoint φ u t) :=
  (H.exitL_F_le_I₀ P φ u).trans
    (H.I₀_trial_antitone P E S N U L hφ hu ht (right_mem_Icc.mpr (T_lt_F M).le) ht.2)

theorem correctedK_face_liminf_nonneg_of_later (D : ClampsSign P)
    (hx : x ∈ Icc (T M) (F M) ∩ faceTimes α h) (hy : y ∈ Icc (T M) (F M) ∩ faceTimes α h)
    (ht : t ∈ Ioo x y) (hg : K₀ P (facePoint α h t) < correctedK P (facePoint α h t))
    (hd : ∀ A, LaterExit P (α - sin t) (trialU (facePoint α h t)) t A →
      ∃ m : ℝ, 0 ≤ m ∧ HasDerivAt (fun w => exitK P A (facePoint α h w)) m t) :
    0 ≤ liminf (fun w => (slope (fun v => correctedK P (facePoint α h v)) t w : EReal))
      (𝓝[>] t) := by
  have hm : t ∈ Ioo (T M) (F M) := ⟨hx.1.1.trans_lt ht.1, ht.2.trans_le hy.1.2⟩
  obtain ⟨hφ, hu⟩ := positivePath_trialU_strict hx.2 hy.2 ht
  have hF := H.exitL_F_le_I₀_of_middle P E S N U L (Ioo_subset_Icc_self hφ) hu.le
    (Ioo_subset_Icc_self hm)
  obtain ⟨A, hA, he⟩ := (lowerExit_isGreatest P (α - sin t) (trialU (facePoint α h t))
    (Ioo_subset_Icc_self hm)).1
  obtain ⟨hc, _, hnow | hw⟩ := strict_exit_max_cases P D (p := facePoint α h t)
    rfl hm hφ hu hg hF hA he
  · subst A
    exact immediateExitK_liminf_nonneg P D hφ ⟨hm.1.le, hm.2⟩ hc
  obtain ⟨m, hn, hd'⟩ := hd A hw
  exact (EReal.coe_nonneg.mpr hn).trans (fixedExitK_le_liminf P D hφ hm.1.le
    ⟨hw.later.1, hw.later.2.le⟩ hc hd'.hasDerivWithinAt)

end CrossingSigns

theorem LaterExit.isExitMin_iff {P : ProfileBounds M} {φ u t y : ℝ}
    (hw : LaterExit P φ u t A) :
    IsExitMin P φ u A y ↔ y ∈ Ioo (exitAngle M A) (π - exitAngle M A) ∧
      exitCandidate P φ u A y = exitL P φ u A := by
  rw [exitCandidate_eq_exitL_iff P φ u y (Ioo_subset_Icc_self hw.mem_middle)]
  exact ⟨fun h => ⟨exitMinimum_interior P hw.height hw.mem_middle h.1 h.2, h.2⟩,
    fun h => ⟨Ioo_subset_Icc_self h.1, h.2⟩⟩

theorem LaterExit.exists_interior_min {P : ProfileBounds M} {φ u t : ℝ}
    (hw : LaterExit P φ u t A) :
    ∃ y ∈ Ioo (exitAngle M A) (π - exitAngle M A),
      exitCandidate P φ u A y = exitL P φ u A ∧ IsLocalMin (exitCost P φ u A) y := by
  have hA := Ioo_subset_Icc_self hw.mem_middle
  have hm := exitArgmin_spec P φ u hA
  obtain ⟨hy, he⟩ := hw.isExitMin_iff.mp hm
  exact ⟨exitArgmin P φ u A, hy, he, (exitCost_isMinOn P hA hm.2).isLocalMin
    (Icc_mem_nhds hy.1 hy.2)⟩

theorem LaterExit.existsUnique_interior_min {P : ProfileBounds M} {φ u t : ℝ}
    (hw : LaterExit P φ u t A) (U : UniqueSign P) :
    ∃! y, y ∈ Ioo (exitAngle M A) (π - exitAngle M A) ∧
      exitCandidate P φ u A y = exitL P φ u A ∧ IsLocalMin (exitCost P φ u A) y := by
  obtain ⟨y, hy, he, hm⟩ := hw.exists_interior_min
  refine ⟨y, ⟨hy, he, hm⟩, ?_⟩
  rintro z ⟨hz, hz', _⟩
  exact (exitL_unique P U hw.height hw.mem_middle).unique
    ⟨Ioo_subset_Icc_self hz, hz'⟩ ⟨Ioo_subset_Icc_self hy, he⟩

theorem LaterExit.exitL_hasDerivAt_zero {P : ProfileBounds M} {φ u t : ℝ}
    (hw : LaterExit P φ u t A) (U : UniqueSign P) : HasDerivAt (exitL P φ u) 0 A := by
  have hy := exitArgmin_spec P φ u (Ioo_subset_Icc_self hw.mem_middle)
  have hd := (exitL_hasFDerivAt P U hw.height hw.mem_middle hy).comp_hasDerivAt_of_eq A
    ((hasDerivAt_id' A).prodMk (hasDerivAt_const A (φ, u))) rfl
  exact hd.congr_deriv (hw.isLocalMax.hasDerivAt_eq_zero hd)

theorem LaterExit.exitCandidate_hasDerivAt_zero {P : ProfileBounds M} {φ u t y : ℝ}
    (hw : LaterExit P φ u t A) (U : UniqueSign P) (hy : IsExitMin P φ u A y) :
    HasDerivAt (fun a => exitCandidate P φ u a y) 0 A :=
  (exitL_hasDerivAt_iff_candidate P U (a := id) (v := fun _ => φ) (w := fun _ => u)
    (t := A) hw.height hw.mem_middle hy differentiableAt_id (differentiableAt_const _)
    (differentiableAt_const _)).mp (hw.exitL_hasDerivAt_zero U)

namespace LaterExit

variable {P} {φ u t y g : ℝ}

theorem exitH_eq_zero (hw : LaterExit P φ u t A) (U : UniqueSign P) (hy : IsExitMin P φ u A y)
    (hg : IsExitSlope P φ u A y g) : exitH P φ A y g = 0 := by
  have hs := middle_sin_pos (Ioo_subset_Icc_self hw.mem_middle)
  have he := (exitCandidate_fixed_y_hasDerivAt P φ u y g hw.mem_middle).unique
    (hw.exitCandidate_hasDerivAt_zero U hy)
  rwa [exitCandidateA, hg.stationary, sub_self, mul_zero, zero_div, add_zero,
    div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hs.ne')] at he

theorem stationarity (hw : LaterExit P φ u t A) (U : UniqueSign P) (hy : IsExitMin P φ u A y) :
    y ∈ Ioo (T M) (π - exitAngle M A) ∧
      ∃! g, IsExitSlope P φ u A y g ∧ exitH P φ A y g = 0 := by
  have ht := T_lt_of_exitCandidate_stationary P hw.height hw.mem_middle hy
    (hw.exitCandidate_hasDerivAt_zero U hy)
  obtain ⟨g, hg, huniq⟩ := exitMinimum_existsUnique_slope P hw.height hw.mem_middle hy
  exact ⟨⟨ht, (hw.isExitMin_iff.mp hy).1.2⟩,
    g, ⟨hg, hw.exitH_eq_zero U hy hg⟩, fun _ h => huniq _ h.1⟩

theorem face_stationarity {α h : ℝ}
    (hw : LaterExit P (α - sin t) (trialU (facePoint α h t)) t A) (U : UniqueSign P) :
    let φ := α - sin t
    let u := trialU (facePoint α h t)
    ∃! y, IsExitMin P φ u A y ∧ y ∈ Ioo (T M) (π - exitAngle M A) ∧
      ∃! g, IsExitSlope P φ u A y g ∧ exitH P φ A y g = 0 ∧
        HasDerivAt (fun w => exitK P A (facePoint α h w)) (exitE P φ t A y g) t := by
  obtain ⟨y, hy, huniq⟩ := exitMinimum_unique P U hw.height hw.mem_middle
  obtain ⟨hi, g, ⟨hg, hH⟩, hslope⟩ := hw.stationarity U hy
  have hs := (middle_sin_pos (Ioo_subset_Icc_self hw.time)).ne'
  have hd := exitK_face_hasDerivAt P U hs hw.height hw.mem_middle hy hg
  exact ⟨y, ⟨hy, hi, g, ⟨hg, hH, hd⟩, fun _ hz => hslope _ ⟨hz.1, hz.2.1⟩⟩,
    fun _ hz => huniq _ hz.1⟩

end LaterExit

def LaterExitSign : Prop :=
  ∀ ⦃φ u t A y g : ℝ⦄, LaterExit P φ u t A → IsExitMin P φ u A y →
    y ∈ Ioo (T M) (π - exitAngle M A) → IsExitSlope P φ u A y g →
    exitH P φ A y g = 0 → 0 ≤ exitE P φ t A y g

theorem LaterExit.face_hasDerivAt_nonneg {P : ProfileBounds M} {α h t : ℝ}
    (hw : LaterExit P (α - sin t) (trialU (facePoint α h t)) t A)
    (V : UniqueSign P) (hE : LaterExitSign P) :
    ∃ m : ℝ, 0 ≤ m ∧ HasDerivAt (fun w => exitK P A (facePoint α h w)) m t := by
  obtain ⟨y, ⟨hy, hi, g, ⟨hg, hH, hd⟩, _⟩, _⟩ := hw.face_stationarity V
  exact ⟨exitE P (α - sin t) t A y g, hE hw hy hi hg hH, hd⟩

namespace CrossingSigns

variable (H : CrossingSigns M) (O : OutsideSign P) (Q : TightSign P) (C : CutSign P)
  (E : EndpointSigns M) (S : CentralSigns P) (N : FrozenSigns P) (U : RightEdgeSign P)
  (L : LeftEdgeSign M) (D : ClampsSign P) (V : UniqueSign P) (hE : LaterExitSign P)
include H E S N U L D V hE

theorem correctedK_face_liminf_nonneg : CorrectedFaceLowerRight P := by
  intro α h x y t hx hy ht hg
  exact H.correctedK_face_liminf_nonneg_of_later P E S N U L D hx hy ht hg
    fun _ hw => hw.face_hasDerivAt_nonneg V hE

theorem correctedK_face_mono (α h : ℝ) :
    MonotoneOn (fun t => correctedK P (facePoint α h t)) (Icc (T M) (F M) ∩ faceTimes α h) :=
  H.correctedK_face_mono_of_liminf P E S
    (H.correctedK_face_liminf_nonneg P E S N U L D V hE) α h

theorem signed_correctedK_face_le (hf : ClosedFace p q) (hp : p.t ≤ F M) (hq : T M ≤ q.t)
    (he : 0 ≤ p.e * q.e) :
    signedPrice M.C_circ (correctedK P) q ≤ signedPrice M.C_circ (correctedK P) p := by
  refine signed_face_le_of_mono (H.correctedK_face_mono P E S N U L D V hE) ?_ hf hp hq he
  intro z hz ht he'
  have hs := (middle_sin_pos ht).trans_eq (e_eq_sin_of_nonneg hz he').symm
  simp [signedPrice, hs.ne', he'.not_gt]

include O Q C

theorem fullK_face_le (hf : ClosedFace p q) (he : 0 ≤ p.e * q.e) :
    fullK P q ≤ fullK P p :=
  (H.correctedK_matchesEnds P O Q C).signed_face_le
    (H.correctedK_face_mono P E S N U L D V hE) hf he

theorem fullK_face_mono (p q : PhysState) (hp : p.IsPriced) (hq : q.IsPriced)
    (hf : IsFaceStep p q) (ha : q.alpha = p.alpha) (he : 0 ≤ p.e * q.e) :
    fullK P q ≤ fullK P p :=
  H.fullK_face_le P O Q C E S N U L D V hE (closedFace_of_step hp hq hf ha) he

end CrossingSigns

def priceContract_of_signs (M : MatchingRootBounds) (P : ProfileBounds M)
    (ivl : IntervalBounds M P) (H : CrossingSigns M) (O : OutsideSign P) (Q : TightSign P)
    (C : CutSign P) (S : CentralSigns P) (N : FrozenSigns P)
    (U : RightEdgeSign P) (L : LeftEdgeSign M) : Interfaces.PriceContract M P ivl where
  K := fullK P
  entry_val := fun _ hp => signedPrice_entry _ hp
  exit_val := fun _ hp => signedPrice_exit _ hp
  trial_mono := H.fullK_trial_mono P O Q C (endpointSigns M) S N U L

end

end DelaunayDirect.MediumAngles
