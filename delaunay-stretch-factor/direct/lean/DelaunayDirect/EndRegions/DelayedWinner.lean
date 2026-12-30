import DelaunayDirect.EndRegions.Saturation
import DelaunayDirect.EndRegions.TrialDerivative

noncomputable section
namespace DelaunayDirect.EndRegions
open Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {φ z t s : ℝ}

def rawGain (P : ProfileBounds M) (φ z s : ℝ) :=
  w P φ z s - w P (π - φ) (-z) s - z + M.C_circ * cos φ

lemma w_le_trialReward (P : ProfileBounds M) (φ z s : ℝ) :
    w P φ z s ≤ trialReward P φ z s :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma A₁_le_trialReward (P : ProfileBounds M) (φ z s : ℝ) :
    A₁ P φ z ≤ trialReward P φ z s :=
  (le_max_right _ _).trans (le_max_left _ _)

structure IsDelayedWinner (P : ProfileBounds M) (φ z t s : ℝ) : Prop where
  hφ : φ ∈ Icc 0 π
  hz : z ∈ Ioo (-1) 1
  ht : t ∈ Ioc 0 bCap
  hs : s ∈ Ioc t bCap
  improves : trialReward P φ z t < W P φ z t
  wins : W P φ z t = w P φ z s

private lemma EndRegionBounds.delayed_of_first (cert : EndRegionBounds M P)
    (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hs : s ∈ Ioc t bCap) (hi : trialReward P φ z t < W P φ z t)
    (hw : W P φ z t = b₁ P φ z s) : IsDelayedWinner P φ z t s := by
  have wall : ¬(z = -1 ∨ z = 1) :=
    fun h => hi.ne (cert.W_eq_trialReward_of_saturated hφ h ht ht).symm
  have ha := (A₁_le_trialReward P φ z t).trans_lt (hi.trans_eq hw)
  have hraw := (lt_max_iff.mp ha).resolve_right (lt_irrefl _)
  exact ⟨hφ, ⟨hz.1.lt_of_ne fun h => wall (.inl h.symm), hz.2.lt_of_ne fun h => wall (.inr h)⟩,
    ht, hs, hi, hw.trans (max_eq_left hraw.le)⟩

theorem EndRegionBounds.delayed_of_max (cert : EndRegionBounds M P)
    (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hi : trialReward P φ z t < W P φ z t) (hs : s ∈ Icc t bCap)
    (hw : trialReward P φ z s = W P φ z t) :
    IsDelayedWinner P φ z t s ∨ IsDelayedWinner P (π - φ) (-z) t s := by
  have hs' : s ∈ Ioc t bCap :=
    ⟨hs.1.lt_of_ne fun h => hi.ne ((congrArg (trialReward P φ z) h).trans hw), hs.2⟩
  rcases le_total (z - M.C_circ * cos φ + b₁ P (π - φ) (-z) s) (b₁ P φ z s) with h | h
  · exact Or.inl (cert.delayed_of_first hφ hz ht hs' hi (hw.symm.trans (max_eq_left h)))
  rw [trialReward_reflect, W_reflect P hφ hz ht] at hi
  rw [trialReward, max_eq_right h, W_reflect P hφ hz ht] at hw
  exact Or.inr (cert.delayed_of_first (reflect_phi hφ) (reflect_label hz) ht hs'
    (lt_of_add_lt_add_left hi) (add_left_cancel hw.symm))

theorem EndRegionBounds.delayed_winner (cert : EndRegionBounds M P)
    (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hi : trialReward P φ z t < W P φ z t) :
    ∃ s, IsDelayedWinner P φ z t s ∨ IsDelayedWinner P (π - φ) (-z) t s := by
  obtain ⟨s, hs, hw⟩ := (W_isGreatest P hφ hz ht).1
  exact ⟨s, cert.delayed_of_max hφ hz ht hi hs hw⟩

lemma immediate_lt_K₀_iff (P : ProfileBounds M) (φ z : ℝ) (ht : t ∈ Ioc 0 bCap) :
    convertReward M φ z t (trialReward P φ z t) < K₀ P φ z t ↔
      trialReward P φ z t < W P φ z t := by
  unfold K₀ convertReward
  rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ (mul_pos (by norm_num) (sin_pos_on_cap ht))]

namespace IsDelayedWinner
variable (h : IsDelayedWinner P φ z t s)
include h

lemma z_mem : z ∈ Icc (-1) 1 := Ioo_subset_Icc_self h.hz

lemma s_mem : s ∈ Ioc 0 bCap := ⟨h.ht.1.trans h.hs.1, h.hs.2⟩

lemma j_lt : j z s < s := (j_strictMono h.s_mem h.hz.2).trans_eq (j_one s)

lemma isMaxOn : IsMaxOn (w P φ z) (Icc t bCap) s := by
  intro y hy
  exact (w_le_trialReward P φ z y).trans
    ((trialReward_le_W P h.hφ h.z_mem h.ht hy).trans_eq h.wins)

theorem values :
    B P (π - φ) < w P φ z s ∧ A₁ P φ z < w P φ z s ∧ 0 ≤ rawGain P φ z s := by
  have hi := h.improves.trans_eq h.wins
  refine ⟨?_, (A₁_le_trialReward P φ z t).trans_lt hi, ?_⟩
  · rw [← A₁_reflect P φ z]
    rw [trialReward_reflect] at hi
    exact (add_le_add_right (A₁_le_trialReward P (π - φ) (-z) t) _).trans_lt hi
  have hw := (trialReward_le_W P h.hφ h.z_mem h.ht (Ioc_subset_Icc_self h.hs)).trans_eq h.wins
  rw [trialReward_reflect] at hw
  unfold rawGain
  linarith only [hw, w_le_trialReward P (π - φ) (-z) s]

lemma mass_le_one : m P (r φ z s) (j z s) ≤ 1 :=
  m_le_one_of_raw_wins P h.hφ (Ioo_subset_Ico_self h.hz) h.s_mem h.values.2.1.le

theorem projected : r φ z s ∈ Ioo (T M) (F M) := by
  constructor
  · have hp := (w_nonneg P h.hφ h.z_mem h.ht).trans
      (w_le_trialReward P φ z t) |>.trans_lt (h.improves.trans_eq h.wins)
    exact lt_of_not_ge fun hl => hp.ne (by rw [w, G_left P hl, mul_zero])
  exact lt_of_not_ge fun hf => h.mass_le_one.not_gt
    (one_lt_m_above P ⟨hf, (r_mem h.hφ h.z_mem h.s_mem).2⟩ (j_mem h.z_mem h.s_mem))

lemma phi_gt : T M < φ :=
  h.projected.1.trans ((r_strictMono φ h.s_mem h.hz.2).trans_eq (r_one φ s))

lemma sum_lt : r φ z s + j z s < 2.5 :=
  lt_of_not_ge fun hl => h.mass_le_one.not_gt
    (one_lt_m_of_le_add P (Ioo_subset_Icc_self h.projected) (j_mem h.z_mem h.s_mem) hl)

lemma hasDerivAt : HasDerivAt (w P φ z) (deriv (w P φ z) s) s :=
  (w_hasDerivAt_trial P h.z_mem h.s_mem h.projected.1.ne' h.projected.2.ne).differentiableAt
    |>.hasDerivAt

theorem trialE_nonneg : 0 ≤ trialE P φ z s := by
  have hd : 0 ≤ deriv (w P φ z) s := by
    apply nonneg_of_left_max h.hasDerivAt.hasDerivWithinAt
    filter_upwards [Icc_mem_nhdsLT_of_mem h.hs] with y hy using h.isMaxOn hy
  rw [← mul_nonneg_iff_of_pos_left (sub_pos.mpr h.j_lt),
    ← w_trial_deriv P h.z_mem h.s_mem h.projected.1.ne' h.projected.2.ne]
  exact mul_nonneg (sq_nonneg _) hd

theorem stationary_of_lt_cap (hs : s < bCap) : HasDerivAt (w P φ z) 0 s := by
  have hm := h.isMaxOn.isLocalMax (Icc_mem_nhds h.hs.1 hs)
  exact h.hasDerivAt.congr_deriv hm.deriv_eq_zero

end IsDelayedWinner
end DelaunayDirect.EndRegions
