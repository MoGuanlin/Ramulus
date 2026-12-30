import DelaunayDirect.PriceBridge.Coordinates
import DelaunayDirect.MixedFaces

namespace DelaunayDirect.PriceBridge

open MediumAngles SignChanges Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u t : ℝ}

local notation "𝒟" => profileCandidates P (r₁ M)

theorem candidates_W_isLeast (H : CrossingSigns M) (hc : ProfileGrid.IsCrossing P (r₁ M))
    (φ u : ℝ) (ht : t ∈ Icc (T M) (π - b M)) :
    IsLeast ((𝒟).W M.C_circ φ u t '' (𝒟).X t) (WTrial P φ u t) := by
  rw [candidates_X, (candidates_W P H hc φ u ht.1).image_eq]
  exact H.WTrial_isLeast P φ u ht.1 (trial_sin_pos ht)

theorem WTrial_eq_I₀ (H : CrossingSigns M) (S : CentralSigns P)
    (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) (ht : t ∈ Icc (T M) (b M)) :
    WTrial P φ u t = I₀ P (trialPoint φ u t) := by
  have hp := trialPoint_closed hφ hu
    ⟨(raw_acute ht).1.le, (raw_acute ht).2.le.trans (half_lt_self pi_pos).le⟩
  rw [WTrial, I₀, priceI, priceI, H.K₀_lower P (endpointSigns M) S hp rfl ht.2]
  rfl

theorem WTrial_le_I₀ (H : CrossingSigns M) (S : CentralSigns P)
    (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) (ht : t ∈ Icc (T M) (π - b M)) :
    WTrial P φ u t ≤ I₀ P (trialPoint φ u t) := by
  rcases le_total t (b M) with hl | hr
  · exact (WTrial_eq_I₀ P H S hφ hu ⟨ht.1, hl⟩).le
  have hmid : t ∈ Icc (b M) (π - b M) := ⟨hr, ht.2⟩
  have ho := H.W_lt_supplement P (endpointSigns M) hmid (φ + sin t) (trialHeight φ u t)
  have hw : WState P (trialPoint φ u t) ≤ K₀ P (trialPoint φ u t) := by
    rw [K₀_central P (p := trialPoint φ u t) hmid, median]
    exact (le_min le_rfl ho.le).trans (le_max_left _ _)
  exact div_le_div_of_nonneg_right (add_le_add_left (add_le_add_right hw _) _)
    (trial_sin_pos ht).le

theorem positive_minimum (H : CrossingSigns M) (hc : ProfileGrid.IsCrossing P (r₁ M))
    (S : CentralSigns P) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    ∀ τ ∈ Icc (T M) (π - (𝒟).b), ∃ z ≤ I₀ P (trialPoint φ u τ),
      IsLeast ((𝒟).W M.C_circ φ u τ '' (𝒟).X τ) z := by
  intro τ hτ
  rw [candidates_b] at hτ
  exact ⟨_, WTrial_le_I₀ P H S hφ hu hτ, candidates_W_isLeast P H hc φ u hτ⟩

theorem reflected_minimum (H : CrossingSigns M) (hc : ProfileGrid.IsCrossing P (r₁ M))
    (S : CentralSigns P) (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    ∀ σ ∈ Icc (T M) (𝒟).b,
      IsLeast ((𝒟).W M.C_circ φ (-u) σ '' (𝒟).X σ) (-I₀ P (trialPoint φ u (π - σ))) := by
  intro σ hσ
  rw [candidates_b] at hσ
  rw [← I₀_supplement P, supplement_trialPoint, sub_sub_cancel,
    ← WTrial_eq_I₀ P H S hφ ((abs_neg u).trans_le hu) hσ]
  exact candidates_W_isLeast P H hc φ (-u) ⟨hσ.1, hσ.2.trans (b_le_supplement M)⟩

theorem laterExitSign_of_cert (n : SignChangeBounds) (S : CentralSigns P)
    (N : FrozenSigns P) (U : RightEdgeSign P) (L : LeftEdgeSign M) : LaterExitSign P := by
  have H := crossingSigns_of_cert P n
  have hc := n.isCrossing P
  rw [crossingPoint_eq P n] at hc
  intro φ u t A y g hw hmin hy hg hH
  have hφ := Ioo_subset_Icc_self hw.orientation
  have hA := Ioo_subset_Icc_self hw.mem_middle
  obtain ⟨gg, hs⟩ := exitSlope_of_incident P ⟨hy.1, (exitInterval_subset hA hmin.1).2⟩ hg
  rw [← exitPoint_E P φ t A y g gg]
  exact delayed_nonneg (x := exitPoint P φ A y g gg) (u := u)
    (I₀ := fun v => I₀ P (trialPoint φ u v)) (L := exitL P φ u A)
    (n.delayedCover hc (exitAngle_isExitInverse M)) ⟨hw.time.1.le, hw.later.1.le⟩ hw.later.2.le
    (exitAngle_mem hA) (exitAngle_eq hA) hφ hw.height.le hs (exitPoint_stationary P gg hmin hg hH)
    (hc.cut_lt_start n.steps n.clock).le
    (H.I₀_trial_antitone P (endpointSigns M) S N U L hφ hw.height.le) hw.active
    (exitL_le_candidates P φ u y g gg hA) (positive_minimum P H hc S hφ hw.height.le)
    (reflected_minimum P H hc S hφ hw.height.le)

structure PriceBridgeCert (M : MatchingRootBounds) (P : ProfileBounds M) : Prop where
  delayed : SignChangeBounds
  outside : OutsideSign P
  tight : TightSign P
  mixed : MixedFaces.MixedSignCert P
  central : CentralSigns P
  frozen : FrozenSigns P
  rightEdge : RightEdgeSign P
  leftEdge : LeftEdgeSign M
  unique : UniqueSign P

def twoSignPrice (M : MatchingRootBounds) (P : ProfileBounds M)
    (ivl : IntervalBounds M P) (cert : PriceBridgeCert M P) :
    Interfaces.TwoSignPrice M.C_circ :=
  MixedFaces.twoSignPrice_of_certs M P ivl (crossingSigns_of_cert P cert.delayed)
    cert.outside cert.tight cert.mixed cert.central cert.frozen cert.rightEdge cert.leftEdge
    cert.unique (laterExitSign_of_cert P cert.delayed cert.central cert.frozen
      cert.rightEdge cert.leftEdge)

end

end DelaunayDirect.PriceBridge
