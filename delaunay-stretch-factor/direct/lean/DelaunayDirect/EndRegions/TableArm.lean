import DelaunayDirect.EndRegions.TableEndpoints
import DelaunayDirect.EndRegions.ClosedTrial

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {r t a b : ℝ}

namespace SignedTable

structure LowerAgreement (P : ProfileBounds M) (r t : ℝ) : Prop where
  saturated : (positive P r t).IsSaturated
  lower : coordsOfState (positive P r t) ∈ positiveLowerDomain M
  price : Kend P (positive P r t) = k P r t

lemma LowerAgreement.mem_endDomain (h : LowerAgreement P r t) :
    coordsOfState (positive P r t) ∈ endDomain M :=
  Or.inl ⟨h.lower.1, h.lower.2.2⟩

theorem LowerAgreement.quotient (h : LowerAgreement P r t) :
    trialI M.C_circ (Kend P) (positive P r t) =
      1 - M.C_circ * cos r + 2 * P.V_ext r := by
  have ht : t ∈ Ioc 0 (T M) := h.lower.2
  rw [trialI, h.price, k, sin_add]
  dsimp only [positive]
  rw [div_eq_iff (sin_pos_on_cap (lowerAngle_mem_cap ht)).ne']
  ring

theorem LowerAgreement.trial (ha : LowerAgreement P r a) (hb : LowerAgreement P r b)
    (hab : a ≤ b) :
    IsTrialStep (sin b) (sin a) (positive P r a) (positive P r b) := by
  have hs {t : ℝ} (h : LowerAgreement P r t) : 0 < sin t :=
    sin_pos_on_cap (lowerAngle_mem_cap (M := M) h.lower.2)
  refine ⟨hs hb, hs ha, ha.saturated.1, hb.saturated.1, rfl, hab, mul_comm _ _, mul_comm _ _, ?_⟩
  dsimp only [positive, H]
  rw [cos_add, cos_add]
  ring

end SignedTable

open SignedTable

namespace EndRegionBounds

variable (cert : EndRegionBounds M P)
include cert

lemma x_mem_arm : M.x_star ∈ Icc (T M) M.x_star := ⟨cert.x_star_regular.1.le, le_rfl⟩

lemma y_mem_arm : M.y_star ∈ Ioo (T M) M.x_star := by
  obtain ⟨hl, hu⟩ := cert.return_bounds.1
  constructor <;> linarith [M.hr0_bounds, cert.x_star_bounds.1]

lemma arm_subset_domR : Icc (T M) M.x_star ⊆ domR :=
  Icc_subset_Icc (T_mem_domR M).1 (by linarith [cert.x_star_bounds.2])

theorem lower_agreement (hr : r ∈ Icc (T M) M.x_star) (ht : t ∈ Ioc 0 (T M)) :
    LowerAgreement P r t :=
  ⟨cert.positive_saturated hr ⟨ht.1, ht.2.trans_lt ((cuts M).2.1.trans (cuts M).2.2)⟩,
    ⟨cert.positive_closed hr ht, ht⟩, cert.Kend_positive_eq_k hr ht⟩

lemma arm_angle (hr : r ∈ Icc (T M) M.x_star) :
    P.beta_ext r = beta M r ∧ beta M r ∈ Ioo 0 P_pi2 :=
  ⟨beta_ext_eq_beta P ⟨hr.1, (cert.arm_subset_domR hr).2⟩, beta_mem (cert.arm_subset_domR hr)⟩

theorem arm_saturated (hr : r ∈ Icc (T M) M.x_star) :
    (positive P r (beta M r)).IsSaturated := by
  have h := (cert.arm_angle hr).2
  exact cert.positive_saturated hr ⟨h.1, h.2.trans ((half_pi_mem_gap M).2.trans (cuts M).2.2)⟩

lemma arm_lt_upper (hr : r ∈ Icc (T M) M.x_star) : beta M r < F M :=
  (cert.arm_angle hr).2.2.trans (half_pi_mem_gap M).2

theorem arm_mem_endDomain_iff (hr : r ∈ Icc (T M) M.x_star) :
    coordsOfState (positive P r (beta M r)) ∈ endDomain M ↔ beta M r ≤ T M := by
  rw [mem_endDomain_iff, and_iff_right (IsClosedState.of_physical
    (.inr (.inr (cert.arm_saturated hr).1)))]
  exact or_iff_left (cert.arm_lt_upper hr).not_ge

theorem Kend_arm (hr : r ∈ Icc (T M) M.x_star)
    (he : coordsOfState (positive P r (beta M r)) ∈ endDomain M) :
    Kend P (positive P r (beta M r)) = k P r (beta M r) :=
  cert.Kend_positive_eq_k hr ⟨(cert.arm_angle hr).2.1, (cert.arm_mem_endDomain_iff hr).mp he⟩

theorem arm_tail (hr : r ∈ Icc M.y_star M.x_star) :
    beta M r < T M ∧ LowerAgreement P r (beta M r) := by
  have hy := Ioo_subset_Icc_self cert.y_mem_arm
  have hm : r ∈ Icc (T M) M.x_star := ⟨hy.1.trans hr.1, hr.2⟩
  have h := (beta_strictAntiOn M).antitoneOn
    (cert.arm_subset_domR hy) (cert.arm_subset_domR hm) hr.1
  obtain ⟨_, _, _, hβ⟩ := cert.match_angles
  have ht : beta M r < T M := by linarith only [h, hβ.2, M.hr0_bounds]
  exact ⟨ht, cert.lower_agreement hm ⟨(cert.arm_angle hm).2.1, ht.le⟩⟩

theorem x_trial_bounds : beta M M.x_star < TStar M ∧
    Icc (beta M M.x_star) (TStar M) ⊆ Ioo 0 (T M) := by
  obtain ⟨hx, ht, _⟩ := cert.match_angles
  exact ⟨by linarith [hx.2, ht.1], Icc_subset_Ioo (by linarith [hx.1])
    (by linarith [ht.2, M.hr0_bounds])⟩

theorem y_trial_bounds : RStar M < beta M M.y_star ∧
    Icc (RStar M) (beta M M.y_star) ⊆ Ioo 0 (T M) := by
  obtain ⟨_, _, hr, hy⟩ := cert.match_angles
  exact ⟨by linarith [hr.2, hy.1], Icc_subset_Ioo (by linarith [hr.1])
    (by linarith [hy.2, M.hr0_bounds])⟩

theorem x_trial (ht : t ∈ Icc (beta M M.x_star) (TStar M)) :
    LowerAgreement P M.x_star t :=
  cert.lower_agreement cert.x_mem_arm (Ioo_subset_Ioc_self (cert.x_trial_bounds.2 ht))

theorem y_trial (ht : t ∈ Icc (RStar M) (beta M M.y_star)) :
    LowerAgreement P M.y_star t :=
  cert.lower_agreement (Ioo_subset_Icc_self cert.y_mem_arm)
    (Ioo_subset_Ioc_self (cert.y_trial_bounds.2 ht))

theorem x_trial_step :
    IsTrialStep (sin (TStar M)) (sin (beta M M.x_star))
      (positive P M.x_star (beta M M.x_star)) (positive P M.x_star (TStar M)) := by
  have h := cert.x_trial_bounds.1.le
  exact (cert.x_trial ⟨le_rfl, h⟩).trial (cert.x_trial ⟨h, le_rfl⟩) h

theorem y_trial_step :
    IsTrialStep (sin (beta M M.y_star)) (sin (RStar M))
      (positive P M.y_star (RStar M)) (positive P M.y_star (beta M M.y_star)) := by
  have h := cert.y_trial_bounds.1.le
  exact (cert.y_trial ⟨le_rfl, h⟩).trial (cert.y_trial ⟨h, le_rfl⟩) h

end EndRegionBounds
end DelaunayDirect.EndRegions
