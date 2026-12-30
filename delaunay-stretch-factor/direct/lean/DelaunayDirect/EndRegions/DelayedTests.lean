import DelaunayDirect.EndRegions.DelayedWinner
import DelaunayDirect.EndRegions.RawFaceTail

noncomputable section
namespace DelaunayDirect.EndRegions
open Real Set PriceChecks

variable {M : MatchingRootBounds} {P : ProfileBounds M} {φ z t s : ℝ}

def trialK (z s : ℝ) := (1 + z * sinc s) / (1 + sinc (j z s))
def trialRatio (z s : ℝ) := (1 / sinc s + z) * sinc (j z s) / (1 + sinc (j z s))

def trialD (z s : ℝ) :=
  let k := trialK z s
  s * (sinc (s / 2) ^ 2 / 2 + cos s * k ^ 2 * sinc (j z s / 2) ^ 2 / 2 -
    (1 - k) ^ 2 * mu (s - j z s))

def scaledTrialE (P : ProfileBounds M) (φ z s : ℝ) :=
  G P (r φ z s) * trialD z s - trialK z s * sinc (j z s) * Gslope P (r φ z s) *
    (sinc (s - j z s) + cos s)

lemma sinc_pos_on_cap (hs : s ∈ Icc 0 bCap) : 0 < sinc s := by
  apply sinc_pos
  rw [abs_of_nonneg hs.1]
  linarith [hs.2, bCap_lt_half_pi, pi_pos]

lemma mul_trialK (hz : z ∈ Icc (-1) 1) (hs : s ∈ Icc 0 bCap) :
    s * trialK z s = j z s := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, j, e_zero]
  have hp := sinc_pos_on_cap (Ioc_subset_Icc_self (j_mem hz ⟨h, hs.2⟩))
  rw [trialK, ← mul_div_assoc, div_eq_iff (by positivity), mul_add, mul_one,
    mul_left_comm s z, mul_sinc_eq_sin, mul_add, mul_one, mul_sinc_eq_sin, j_add_sin]

lemma trialK_eq (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    trialK z s = j z s / s := by
  rw [eq_div_iff hs.1.ne', mul_comm, mul_trialK hz (Ioc_subset_Icc_self hs)]

lemma trialRatios_zero (z : ℝ) :
    trialK z 0 = (1 + z) / 2 ∧ trialRatio z 0 = (1 + z) / 2 := by
  norm_num [trialK, trialRatio, j, e_zero]

lemma trialRatio_eq (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    trialRatio z s = sin (j z s) / sin s := by
  have hp := sinc_pos_on_cap (Ioc_subset_Icc_self hs)
  calc
    _ = trialK z s * sinc (j z s) / sinc s := by
      unfold trialRatio trialK
      field_simp
    _ = _ := by
      rw [div_eq_div_iff hp.ne' (sin_pos_on_cap hs).ne', ← mul_sinc_eq_sin s,
        ← mul_sinc_eq_sin (j z s)]
      linear_combination sinc s * sinc (j z s) * mul_trialK hz (Ioc_subset_Icc_self hs)

private lemma sinc_half_sq (x : ℝ) : x ^ 2 * (sinc (x / 2) ^ 2 / 2) = 1 - cos x := by
  have h := cos_two_mul_eq_one_sub (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← mul_sinc_eq_sin] at h
  linarith

private lemma sq_mul_mu (x : ℝ) : x ^ 2 * mu x = 1 - sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [mu, ite_eq_right hx, mul_div_cancel₀ _ (pow_ne_zero 2 hx)]

lemma mul_trialD (hz : z ∈ Icc (-1) 1) (hs : s ∈ Icc 0 bCap) :
    s * trialD z s = sinc (s - j z s) - cos (j z s) * cos s := by
  calc
    _ = s ^ 2 * (sinc (s / 2) ^ 2 / 2) +
        cos s * ((s * trialK z s) ^ 2 * (sinc (j z s / 2) ^ 2 / 2)) -
        (s - s * trialK z s) ^ 2 * mu (s - j z s) := by unfold trialD; ring
    _ = _ := by rw [mul_trialK hz hs, sinc_half_sq, sinc_half_sq, sq_mul_mu]; ring

lemma scaledTrialE_eq (P : ProfileBounds M) (φ : ℝ) (hz : z ∈ Icc (-1) 1)
    (hs : s ∈ Ioc 0 bCap) :
    scaledTrialE P φ z s = (1 + cos (j z s)) * trialE P φ z s / s := by
  have hs' := Ioc_subset_Icc_self hs
  rw [eq_div_iff hs.1.ne', mul_comm, scaledTrialE, mul_sub,
    mul_left_comm s (G P _), mul_trialD hz hs', ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_trialK hz hs', mul_sinc_eq_sin]
  unfold trialE
  linear_combination (sinc (s - j z s) + cos s) * mass_balance P (r φ z s) (j_mem hz hs)

lemma scaledTrialE_zero (P : ProfileBounds M) (φ z : ℝ) :
    scaledTrialE P φ z 0 = -(1 + z) * Gslope P φ := by
  simp [scaledTrialE, trialD, trialK, r, j, e_zero]
  ring

def DelayedBounds (φ z s : ℝ) : Prop :=
  s ∈ Ioo 0.53 0.87 ∧ z < -0.975 ∧ φ - s ∈ Ioo 1.02 1.28 ∧ φ + z * sin s ∈ Ioo 1.14 1.31

namespace IsDelayedWinner
variable (h : IsDelayedWinner P φ z t s)
include h

lemma scaled_nonneg : 0 ≤ scaledTrialE P φ z s := by
  rw [scaledTrialE_eq P φ h.z_mem h.s_mem]
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (j_mem h.z_mem h.s_mem))
  exact div_nonneg (mul_nonneg (by positivity) h.trialE_nonneg) h.s_mem.1.le

theorem ratio_lower (hφ : φ < π - P.R_zero) : 0.003 ≤ sin (j z s) / sin s := by
  have hv : 0 < P.V_ext P.R_zero := by linarith [P.hVR_bounds]
  have hw := sub_pos.mpr (R_lt_F P)
  have hc : 0.003 * 1.6 < P.V_ext P.R_zero / (F M - P.R_zero) := by
    rw [lt_div_iff₀ hw]
    unfold F
    linarith [P.hVR_bounds, P.hR_bounds, M.hr0_bounds, pi_lt_d4]
  have hb : P.V_ext P.R_zero / (F M - P.R_zero) * (φ - T M) ≤ B P (π - φ) := by
    have hx : π - φ ∈ Icc P.R_zero (F M) := ⟨by linarith, sub_le_sub_left h.phi_gt.le π⟩
    refine le_trans (le_of_eq ?_) ((le_div_iff₀ hv).mp (chord_le_B_ratio P hx))
    rw [show φ - T M = F M - P.R_zero - (π - φ - P.R_zero) by unfold F; ring]
    field_simp
  have hr := r_mem h.hφ h.z_mem h.s_mem
  have hl := (G_lipschitz P).dist_le_mul _ hr _
    (show T M ∈ Icc (-bCap) π from ⟨(cuts M).1.le, (cuts M).2.1.le.trans (cuts M).2.2.le⟩)
  rw [Real.dist_eq, G_left P le_rfl, sub_zero, Real.dist_eq, abs_of_pos (sub_pos.mpr h.projected.1),
    NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat] at hl
  have hg : G P (r φ z s) ≤ 1.6 * (φ - T M) := by
    linarith only [(le_abs_self _).trans hl, (r_strictMono φ h.s_mem h.hz.2).trans_eq (r_one φ s)]
  apply le_of_not_gt
  intro hp
  apply h.values.1.not_ge
  calc
    _ ≤ 0.003 * (1.6 * (φ - T M)) := mul_le_mul hp.le hg (G_nonneg P hr.2) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hc.le (sub_nonneg.mpr h.phi_gt.le)).trans hb

theorem bounds_or_centered {R : ℕ → ProfileRowData} (read : ReadsExt R P)
    (test : Exclude R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero)) :
    DelayedBounds φ z s ∨ Centered R M.a0 M.C_circ P.R_zero (P.V_ext P.R_zero) φ z s := by
  have leaf := test φ ⟨h.phi_gt.le, h.hφ.2⟩ z h.z_mem s (Ioc_subset_Icc_self h.s_mem)
    _ _ _ _ _ _ _ _ (read.endG _) (read.piece _) (read.piece _) (read.endG _)
  have hp := trialRatio_eq h.z_mem h.s_mem
  have hn := trialRatio_eq (reflect_label h.z_mem) h.s_mem
  rw [trialRatio] at hp
  rw [trialRatio, ← sub_eq_add_neg] at hn
  dsimp only at leaf
  rw [hp, hn] at leaf
  rcases leaf with ok | lo | hi | sum | ⟨small, left⟩ | slope | mass | neg | hb | ha | gain | mid
  · exact Or.inl ok
  · exact (h.projected.1.not_ge lo.le).elim
  · exact (h.projected.2.not_ge hi.le).elim
  · exact (h.sum_lt.not_ge sum.le).elim
  · exact ((h.ratio_lower left).not_gt small).elim
  · have hr := Ioo_subset_Icc_self h.projected
    have hd := G'_bounds P hr
    rw [← Gslope_middle P hr] at hd
    exact (slope ⟨hd.1.le, hd.2.le⟩).elim
  · have hc := cos_pos_on_cap (Ioc_subset_Icc_self (j_mem h.z_mem h.s_mem))
    have hm := h.mass_le_one
    rw [m, massWith, div_le_iff₀ (by positivity), one_mul] at hm
    exact (hm.not_gt mass).elim
  · exact ((sub_nonneg.mp h.scaled_nonneg).not_gt neg).elim
  · exact (h.values.1.not_ge hb.le).elim
  · exact (h.values.2.1.not_ge ha.le).elim
  · exact (h.values.2.2.not_gt gain).elim
  exact Or.inr mid

end IsDelayedWinner
end DelaunayDirect.EndRegions
