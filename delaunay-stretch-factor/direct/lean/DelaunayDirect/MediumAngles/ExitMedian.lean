import DelaunayDirect.MediumAngles.ExitExtrema
import DelaunayDirect.MediumAngles.TrialSymmetry

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p : PhysState} {t : ℝ}

def correctedI : PhysState → ℝ :=
  pairedMedian (fun p => lowerExit P p.φ (trialU p) p.t) (I₀ P)

def correctedK : PhysState → ℝ := priceK M.C_circ (correctedI P)

theorem correctedI_supplement : SupplementOdd (correctedI P) :=
  pairedMedian_supplement _ (I₀_supplement P)

theorem correctedK_supplement : SupplementOdd (correctedK P) :=
  priceK_supplement _ (correctedI_supplement P)

theorem correctedI_eq_median (p : PhysState) :
    correctedI P p =
      median (lowerExit P p.φ (trialU p) p.t) (I₀ P p) (upperExit P p.φ (trialU p) p.t) := by
  rw [correctedI, pairedMedian, trialU_supplement]
  rfl

theorem correctedI_trialPoint (φ u : ℝ) (ht : t ∈ Icc (T M) (F M)) :
    correctedI P (trialPoint φ u t) =
      median (lowerExit P φ u t) (I₀ P (trialPoint φ u t)) (upperExit P φ u t) := by
  rw [correctedI_eq_median, trialU_trialPoint _ _ (middle_sin_pos ht).ne']
  rfl

theorem I₀_le_upperExit_iff (φ u t : ℝ) :
    I₀ P (trialPoint φ u t) ≤ upperExit P φ u t ↔
      lowerExit P φ (-u) (π - t) ≤ I₀ P (trialPoint φ (-u) (π - t)) := by
  rw [upperExit, ← supplement_trialPoint, I₀_supplement]
  exact ⟨le_neg_of_le_neg, le_neg_of_le_neg⟩

theorem median_eq_middle {x y z : ℝ} (h₁ : x ≤ y) (h₂ : y ≤ z) : median x y z = y := by
  rw [median, min_eq_left (h₁.trans h₂), max_eq_right (h₁.trans h₂),
    min_eq_left h₂, max_eq_right h₁]

theorem correctedI_eq_I₀_of_mem
    (h : I₀ P p ∈ Icc (lowerExit P p.φ (trialU p) p.t) (upperExit P p.φ (trialU p) p.t)) :
    correctedI P p = I₀ P p := by
  rw [correctedI_eq_median, median_eq_middle h.1 h.2]

theorem priceI_correctedK (ht : p.t ∈ Icc (T M) (F M)) :
    priceI M.C_circ (correctedK P) p = correctedI P p := by
  rw [priceI, correctedK, priceK, div_eq_iff (middle_sin_pos ht).ne']
  ring

theorem correctedK_sub_K₀ (ht : p.t ∈ Icc (T M) (F M)) :
    correctedK P p - K₀ P p = sin p.t * (correctedI P p - I₀ P p) := by
  rw [correctedK, priceK, I₀, priceI, mul_sub (sin p.t),
    mul_div_cancel₀ _ (middle_sin_pos ht).ne']
  ring

theorem correctedK_eq_K₀_iff (ht : p.t ∈ Icc (T M) (F M)) :
    correctedK P p = K₀ P p ↔ correctedI P p = I₀ P p := by
  rw [← sub_eq_zero, correctedK_sub_K₀ P ht, mul_eq_zero,
    or_iff_right (middle_sin_pos ht).ne', sub_eq_zero]

end

end DelaunayDirect.MediumAngles
