import DelaunayDirect.EndRegions.EndTrial
import DelaunayDirect.EndRegions.CutImmediate

noncomputable section
namespace DelaunayDirect.EndRegions.Cut

open DirectModel Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z ω : ℝ}

def trialGain (φ z ω : ℝ) :=
  Iend P (trialPoint φ z ω (T M)) - Iend P (trialPoint φ z ω (F M))

lemma T_mem_lower (M : MatchingRootBounds) : T M ∈ Ioc 0 (T M) :=
  ⟨(T_mem_cap M).1, le_rfl⟩

lemma closed_at_T (M : MatchingRootBounds) (hp : IsTrialData φ z ω) :
    IsClosedState (trialPoint φ z ω (T M)) :=
  hp.closed (Ioo_subset_Icc_self (lowerAngle_mem_pi (T_mem_lower M)))

lemma sin_mul_Iend_T (φ z ω : ℝ) :
    sin (T M) * Iend P (trialPoint φ z ω (T M)) =
      T M - P_pi2 + Kminus P (trialPoint φ z ω (T M)) + M.C_circ * cos (T M) * sin φ := by
  unfold Iend trialI
  rw [Kend_lower P (s := trialPoint φ z ω (T M)) le_rfl]
  exact mul_div_cancel₀ _ (sin_pos_on_cap (T_mem_cap M)).ne'

theorem sin_mul_trialGain (φ z ω : ℝ) :
    sin (T M) * trialGain P φ z ω =
      Kminus P (trialPoint φ z ω (T M)) + Kminus P (trialPoint φ z (-ω) (T M)) +
        2 * (T M - P_pi2 + M.C_circ * sin φ * cos (T M)) := by
  have h := Iend_reflectZ P (trialPoint φ z (-ω) (T M))
  rw [reflectZ_trialPoint, neg_neg] at h
  rw [trialGain, F, h, sub_neg_eq_add, mul_add, sin_mul_Iend_T, sin_mul_Iend_T]
  ring

theorem trialGain_neg (φ z ω : ℝ) : trialGain P φ z (-ω) = trialGain P φ z ω := by
  apply mul_left_cancel₀ (sin_pos_on_cap (T_mem_cap M)).ne'
  rw [sin_mul_trialGain, sin_mul_trialGain, neg_neg, add_comm (Kminus P _)]

lemma tiltObjective_affine (φ z θ u v : ℝ) {a b : ℝ} (hab : a + b = 1) :
    tiltObjective P (trialPoint φ z (a * u + b * v) (T M)) θ =
      a * tiltObjective P (trialPoint φ z u (T M)) θ +
      b * tiltObjective P (trialPoint φ z v (T M)) θ := by
  simp only [tiltObjective, trialPoint]
  linear_combination
    (M.C_circ * (cos φ * cos (T M)) * sin θ -
      K₀ P (φ - θ) (z * sin (T M) / sin (T M)) (T M)) * hab

theorem Kminus_concaveOn (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun ω => Kminus P (trialPoint φ z ω (T M))) := by
  have hs {w : ℝ} (hw : w ∈ Icc (-1) 1) := closed_at_T M (φ := φ) (z := z) ⟨hφ, hz, hw⟩
  have hc : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc _ _
  refine ⟨hc, ?_⟩
  intro u hu v hv a b ha hb hab
  obtain ⟨θ, hθ, _, he⟩ := Kminus_attained P (hs (hc hu hv ha hb hab)) (T_mem_lower M)
  simp only [smul_eq_mul] at he ⊢
  rw [← he, tiltObjective_affine P _ _ _ _ _ hab]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Kminus_le_tiltObjective P (hs hu) (T_mem_lower M) hθ) ha)
    (mul_le_mul_of_nonneg_left (Kminus_le_tiltObjective P (hs hv) (T_mem_lower M) hθ) hb)

theorem trialGain_concaveOn (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (trialGain P φ z) := by
  have hc := Kminus_concaveOn P hφ hz
  have hr : ConcaveOn ℝ (Icc (-1 : ℝ) 1)
      (fun ω => Kminus P (trialPoint φ z (-ω) (T M))) := by
    refine ⟨hc.1, ?_⟩
    intro u hu v hv a b ha hb hab
    simpa only [smul_eq_mul, mul_neg, neg_add] using
      hc.2 (reflect_label hu) (reflect_label hv) ha hb hab
  have hsum := (hc.add hr).add_const (2 * (T M - P_pi2 + M.C_circ * sin φ * cos (T M)))
  have ha := sin_pos_on_cap (T_mem_cap M)
  refine (hsum.smul (inv_nonneg.mpr ha.le)).congr ?_
  intro w _
  simp only [smul_eq_mul, Pi.add_apply, ← sin_mul_trialGain, inv_mul_cancel_left₀ ha.ne']

theorem trialGain_one_le (hp : IsTrialData φ z ω) :
    trialGain P φ z 1 ≤ trialGain P φ z ω := by
  have h := (trialGain_concaveOn P hp.hφ hp.hz).ge_on_segment
    (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (Icc_subset_segment hp.hω)
  rwa [trialGain_neg, min_self] at h

end DelaunayDirect.EndRegions.Cut
