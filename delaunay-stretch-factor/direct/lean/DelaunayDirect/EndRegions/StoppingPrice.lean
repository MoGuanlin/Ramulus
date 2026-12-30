import DelaunayDirect.EndRegions.LabelCorrection

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z t σ : ℝ}

def trialReward (φ z σ : ℝ) :=
  max (b₁ P φ z σ) (z - M.C_circ * cos φ + b₁ P (π - φ) (-z) σ)

def W (φ z t : ℝ) := sSup (trialReward P φ z '' Icc t bCap)

def convertReward (M : MatchingRootBounds) (φ z t y : ℝ) :=
  P_pi2 - t - z * sin t - M.C_circ * sin (φ - t) + 2 * sin t * y

def K₀ (φ z t : ℝ) := convertReward M φ z t (W P φ z t)

lemma reflect_phi (hφ : φ ∈ Icc 0 π) : π - φ ∈ Icc 0 π :=
  ⟨sub_nonneg.mpr hφ.2, sub_le_self _ hφ.1⟩

lemma reflect_label (hz : z ∈ Icc (-1) 1) : -z ∈ Icc (-1) 1 :=
  ⟨neg_le_neg hz.2, neg_le.mp (by simpa using hz.1)⟩

lemma b₁_continuousOn_trial (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) :
    ContinuousOn (b₁ P φ z) (Ioc 0 bCap) := by
  have hj : Continuous (j z) := e_continuous.comp
    (continuous_id.add (continuous_const.mul continuous_sin))
  have hr : Continuous (r φ z) := (continuous_const.sub continuous_id).add hj
  have hg := (G_continuous P).comp hr.continuousOn (fun _ hs => r_mem hφ hz hs)
  have hp := (continuous_sin.comp hj).continuousOn.div continuous_sin.continuousOn
    (fun _ hs => (sin_pos_on_cap hs).ne')
  exact (hp.mul hg).sup continuousOn_const

lemma trialReward_continuousOn (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) :
    ContinuousOn (trialReward P φ z) (Ioc 0 bCap) :=
  (b₁_continuousOn_trial P hφ hz).sup (continuousOn_const.add
    (b₁_continuousOn_trial P (reflect_phi hφ) (reflect_label hz)))

theorem W_isGreatest (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) :
    IsGreatest (trialReward P φ z '' Icc t bCap) (W P φ z t) :=
  (isCompact_Icc.image_of_continuousOn ((trialReward_continuousOn P hφ hz).mono
    (Icc_subset_Ioc_left ht.1))).isGreatest_sSup ((nonempty_Icc.mpr ht.2).image _)

lemma trialReward_le_W (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hs : σ ∈ Icc t bCap) : trialReward P φ z σ ≤ W P φ z t :=
  (W_isGreatest P hφ hz ht).2 (mem_image_of_mem _ hs)

lemma b₁_le_W (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hs : σ ∈ Icc t bCap) : b₁ P φ z σ ≤ W P φ z t :=
  (le_max_left _ _).trans (trialReward_le_W P hφ hz ht hs)

lemma trialReward_reflect (φ z σ : ℝ) :
    trialReward P φ z σ = z - M.C_circ * cos φ + trialReward P (π - φ) (-z) σ := by
  rw [trialReward, trialReward, sub_sub_cancel, neg_neg, cos_pi_sub, add_max, max_comm]
  congr 1
  ring

lemma W_reflect (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) :
    W P φ z t = z - M.C_circ * cos φ + W P (π - φ) (-z) t := by
  have hφ' := reflect_phi hφ
  have hz' := reflect_label hz
  apply le_antisymm
  · obtain ⟨s, hs, he⟩ := (W_isGreatest P hφ hz ht).1
    rw [← he, trialReward_reflect]
    exact add_le_add_right (trialReward_le_W P hφ' hz' ht hs) _
  obtain ⟨s, hs, he⟩ := (W_isGreatest P hφ' hz' ht).1
  rw [← he, ← trialReward_reflect]
  exact trialReward_le_W P hφ hz ht hs

lemma convertReward_mono (M : MatchingRootBounds) (φ z : ℝ) (ht : t ∈ Ioc 0 bCap) :
    Monotone (convertReward M φ z t) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h
    (mul_pos (by norm_num) (sin_pos_on_cap ht)).le) _

lemma convertReward_reflect (M : MatchingRootBounds) (φ z t y : ℝ) :
    convertReward M φ z t (z - M.C_circ * cos φ + y) =
      convertReward M (π - φ) (-z) t y := by
  rw [convertReward, convertReward, sub_sub π φ t, sin_pi_sub, sin_add, sin_sub]
  ring

theorem K₀_reflect (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) :
    K₀ P φ z t = K₀ P (π - φ) (-z) t := by
  rw [K₀, W_reflect P hφ hz ht, convertReward_reflect, K₀]

end DelaunayDirect.EndRegions
