import DelaunayDirect.EndRegions.EndPrice
import DelaunayDirect.EndRegions.TiltTrial

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Real Set Topology

lemma le_of_right_nonincrease {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hdec : ∀ t ∈ Ico a b, ∀ᶠ u in 𝓝[>] t, f u ≤ f t) : f b ≤ f a := by
  have hadj (ε : ℝ) (hε : 0 < ε) : f b - ε * b ≤ f a - ε * a := by
    have hcont : ContinuousOn (fun t => f t - ε * t) (Icc a b) :=
      hc.sub (continuousOn_const.mul continuousOn_id)
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
    rcases ht.2.eq_or_lt with rfl | htb
    · exact hm (left_mem_Icc.mpr hab)
    have hn : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t b := Ioo_mem_nhdsGT htb
    obtain ⟨u, hu, hf⟩ := (hn.and (hdec t ⟨ht.1, htb⟩)).exists
    have hlt : f u - ε * u < f t - ε * t :=
      (sub_le_sub hf le_rfl).trans_lt (sub_lt_sub_left (mul_lt_mul_of_pos_left hu.1 hε) _)
    exact (hlt.not_ge (hm (show u ∈ Icc a b from ⟨ht.1.trans hu.1.le, hu.2.le⟩))).elim
  have h (x : ℝ) : Continuous (fun ε => f x - ε * x) := by fun_prop
  have h₀ : (0 : ℝ) ∈ closure (Ioi 0) := by simp
  simpa using (h b).continuousWithinAt.closure_le h₀ (h a).continuousWithinAt hadj

variable {s r : PhysState} {M : MatchingRootBounds} (P : ProfileBounds M)

lemma reflectZ_trialPoint (φ z ω t : ℝ) :
    reflectZ (trialPoint φ z ω t) = trialPoint φ z (-ω) (π - t) := by
  simp only [reflectZ, trialPoint, sin_pi_sub, cos_pi_sub]
  congr 1
  ring

theorem IsClosedTrial.reflectZ (h : IsClosedTrial s r) :
    IsClosedTrial (reflectZ r) (reflectZ s) := by
  cases h with
  | mk hp ha hab hb =>
    rw [reflectZ_trialPoint, reflectZ_trialPoint]
    exact .mk ⟨hp.hφ, hp.hz, reflect_label hp.hω⟩ (sub_pos.mpr hb)
      (sub_le_sub_left hab _) (sub_lt_self _ ha)

abbrev Iend := trialI M.C_circ (Kend P)

theorem Iend_reflectZ (s : PhysState) : Iend P (reflectZ s) = -Iend P s := by
  unfold Iend trialI
  rw [Kend_reflectZ]
  dsimp only [reflectZ, P_pi2]
  rw [sin_pi_sub, cos_pi_sub]
  ring

theorem Iend_reflectY (hs : IsClosedState s) : Iend P (reflectY s) = Iend P s := by
  unfold Iend trialI
  rw [Kend_reflectY P hs]
  simp only [reflectY, sin_pi_sub]

namespace EndRegionBounds
variable {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

theorem Kminus_trial (h : IsClosedTrial s r) (hr : r.t ≤ T M) :
    trialI M.C_circ (Kminus P) r ≤ trialI M.C_circ (Kminus P) s := by
  cases h with
  | @mk φ z ω a b hp ha hab _ =>
    change b ≤ T M at hr
    have hc := (trialI_Kminus_continuousOn P hp).mono (Icc_subset_Ioc ha hr)
    exact le_of_right_nonincrease (f := trialI M.C_circ (Kminus P) ∘ trialPoint φ z ω)
      hab hc (fun t ht => cert.Kminus_trial_local hp (t := t) ⟨ha.trans_le ht.1, ht.2.trans_le hr⟩)

theorem Iend_trial_lower (h : IsClosedTrial s r) (hr : r.t ≤ T M) :
    Iend P r ≤ Iend P s := by
  unfold Iend trialI
  rw [Kend_lower P hr, Kend_lower P (h.angle_le.trans hr)]
  exact cert.Kminus_trial h hr

theorem Iend_trial_upper (h : IsClosedTrial s r) (hs : F M ≤ s.t) :
    Iend P r ≤ Iend P s := by
  have hrev := cert.Iend_trial_lower h.reflectZ (reflectZ_lower_iff.mpr hs)
  rwa [Iend_reflectZ, Iend_reflectZ, neg_le_neg_iff] at hrev

theorem Kplus_trial (h : IsClosedTrial s r) (hs : F M ≤ s.t) :
    trialI M.C_circ (Kplus P) r ≤ trialI M.C_circ (Kplus P) s := by
  simpa only [Iend, trialI, Kend_upper P hs, Kend_upper P (hs.trans h.angle_le)] using
    cert.Iend_trial_upper h hs

theorem Iend_trial_same_end (h : IsClosedTrial s r) (ht : r.t ≤ T M ∨ F M ≤ s.t) :
    Iend P r ≤ Iend P s :=
  ht.elim (cert.Iend_trial_lower h) (cert.Iend_trial_upper h)

theorem Iend_physical_same_end {w w' : ℝ} (h : IsTrialStep w w' s r)
    (ht : r.t ≤ T M ∨ F M ≤ s.t) : Iend P r ≤ Iend P s :=
  cert.Iend_trial_same_end (.of_physical h) ht

end EndRegionBounds
end DelaunayDirect.EndRegions
