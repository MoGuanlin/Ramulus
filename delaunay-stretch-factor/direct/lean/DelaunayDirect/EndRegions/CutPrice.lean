import DelaunayDirect.EndRegions.CutAdded
import DelaunayDirect.EndRegions.CutRawBound

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set SignedTable

variable {M : MatchingRootBounds} {P : ProfileBounds M} {φ z c₁ : ℝ}

namespace Cut

lemma endpoint_distance (hα : φ + z * sin (T M) = P_pi2) :
    min (φ - T M) (F M - φ) = sin (T M) * (1 - |z|) := by
  have hl : φ - T M = sin (T M) * (1 - z) := by
    linarith only [hα, T_add_sin M]
  have hr : F M - φ = sin (T M) * (1 - -z) := by
    linarith only [hα, T_add_sin M, width M]
  rw [hl, hr, ← mul_min_of_nonneg _ _ (sin_pos_on_cap (T_mem_cap M)).le,
    min_sub_sub_left, abs_eq_max_neg]

lemma b₁_price (hc₁ : 0 < c₁) (hz : z ∈ Icc (-1) 1)
    (hα : φ + z * sin (T M) = P_pi2)
    (hraw : convertReward M φ z (T M) (w P φ z (T M)) ≤ -c₁ * (φ - T M)) :
    convertReward M φ z (T M) (b₁ P φ z (T M)) ≤
      -min c₁ 0.02 * sin (T M) * (1 - |z|) := by
  have hφ := phi_mem hz hα
  have hdom := Icc_subset_Icc (T_pos M).le (cuts M).2.2.le hφ
  have hd := le_min (sub_nonneg.mpr hφ.1) (sub_nonneg.mpr hφ.2)
  rw [mul_assoc, ← endpoint_distance hα]
  rcases b₁_winner P hdom hz (T_mem_cap M) with ⟨hw, _⟩ | ⟨hw, hm⟩
  · rw [hw]
    refine hraw.trans ?_
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hd hc₁.le
  rw [hw]
  refine (added_price P hz hα hm).trans ?_
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul (min_le_right _ _) (min_le_right _ _) hd (by norm_num)

def PriceBound (P : ProfileBounds M) (c₂ : ℝ) : Prop :=
  ∀ φ z : ℝ, z ∈ Icc (-1) 1 → φ + z * sin (T M) = P_pi2 →
    K₀ P φ z (T M) ≤ -c₂ * sin (T M) * (1 - |z|)

end Cut

open Cut

theorem EndRegionBounds.K₀_cut_bound (cert : EndRegionBounds M P) :
    ∃ c₂ > 0, PriceBound P c₂ := by
  obtain ⟨c₁, hc₁, hraw⟩ := raw_prices P
  refine ⟨min c₁ 0.02, lt_min hc₁ (by norm_num), fun φ z hz hα => ?_⟩
  obtain ⟨hl, hr⟩ := hraw φ z hz hα
  rw [K₀, cert.W_cut_eq_immediate hz hα, trialReward,
    (convertReward_mono M φ z (T_mem_cap M)).map_max, convertReward_reflect]
  refine max_le (b₁_price hc₁ hz hα hl) ?_
  rw [convertReward_reflect, show F M - φ = π - φ - T M by unfold F; ring] at hr
  simpa only [abs_neg] using b₁_price hc₁ (reflect_label hz) (reflect_alpha hα) hr

end DelaunayDirect.EndRegions
