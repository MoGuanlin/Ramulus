import DelaunayDirect.EndRegions.CenteredGain
import DelaunayDirect.EndRegions.TableInitial

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set SignedTable

variable {M : MatchingRootBounds} {P : ProfileBounds M} {φ z s : ℝ}

namespace Cut

lemma T_mem_cap (M : MatchingRootBounds) : T M ∈ Ioc 0 bCap :=
  ⟨T_pos M, (T_bounds M).2.le⟩

lemma width (M : MatchingRootBounds) : F M - T M = 2 * sin (T M) := by
  unfold F
  have h := T_add_sin M
  unfold P_pi2 at h
  linarith

lemma phi_mem (hz : z ∈ Icc (-1) 1) (hα : φ + z * sin (T M) = P_pi2) :
    φ ∈ Icc (T M) (F M) := by
  have hs := (sin_pos_on_cap (T_mem_cap M)).le
  have hlo := mul_le_mul_of_nonneg_right hz.1 hs
  have hhi := mul_le_mul_of_nonneg_right hz.2 hs
  constructor <;> linarith only [hα, hlo, hhi, T_add_sin M, width M]

lemma reflect_alpha (hα : φ + z * sin (T M) = P_pi2) :
    π - φ + -z * sin (T M) = P_pi2 := by
  unfold P_pi2 at *
  linarith

lemma sin_cap_gap (M : MatchingRootBounds) : sin bCap - sin (T M) < 0.04 := by
  have h := T_add_sin M
  unfold P_pi2 at h
  have hs := sin_le_sub_cube_add_pow_five (show 0 ≤ bCap by unfold bCap; norm_num)
  unfold bCap at hs ⊢
  linarith only [h, hs, M.hr0_bounds.2, pi_gt_d4]

lemma trial_distance (hz : z ∈ Icc (-1) 1) (hα : φ + z * sin (T M) = P_pi2)
    (hs : s ∈ Icc (T M) bCap) :
    |φ + z * sin s - P_pi2| ≤ sin bCap - sin (T M) := by
  have ht := (neg_nonpos.mpr pi_div_two_pos.le).trans (T_pos M).le
  have hlo := sin_le_sin_of_le_of_le_pi_div_two ht (hs.2.trans bCap_lt_half_pi.le) hs.1
  have hhi := sin_le_sin_of_le_of_le_pi_div_two (ht.trans hs.1) bCap_lt_half_pi.le hs.2
  rw [show φ + z * sin s - P_pi2 = z * (sin s - sin (T M)) by rw [← hα]; ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hlo) (abs_le.mpr hz)).trans
    (sub_le_sub hhi le_rfl)

end Cut

open Cut

lemma IsDelayedWinner.cut_alpha_ne (h : IsDelayedWinner P φ z (T M) s)
    (cert : EndRegionBounds M P) : φ + z * sin (T M) ≠ P_pi2 := by
  intro hα
  have hd := (trial_distance h.z_mem hα (Ioc_subset_Icc_self h.hs)).trans_lt (sin_cap_gap M)
  have hl := (abs_lt.mp hd).1
  unfold P_pi2 at hl
  linarith only [hl, pi_gt_d4, (h.bounds cert).2.2.2.2]

theorem EndRegionBounds.W_cut_eq_immediate (cert : EndRegionBounds M P)
    (hz : z ∈ Icc (-1) 1) (hα : φ + z * sin (T M) = P_pi2) :
    W P φ z (T M) = trialReward P φ z (T M) := by
  have hφ : φ ∈ Icc 0 π :=
    Icc_subset_Icc (T_pos M).le (cuts M).2.2.le (phi_mem hz hα)
  refine le_antisymm (le_of_not_gt fun hi => ?_)
    (trialReward_le_W P hφ hz (T_mem_cap M) ⟨le_rfl, (T_bounds M).2.le⟩)
  obtain ⟨s, hw | hw⟩ := cert.delayed_winner hφ hz (T_mem_cap M) hi
  · exact hw.cut_alpha_ne cert hα
  · exact hw.cut_alpha_ne cert (reflect_alpha hα)

end DelaunayDirect.EndRegions
