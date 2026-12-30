import DelaunayDirect.MediumAngles.ExitMedian
import DelaunayDirect.MediumAngles.TrialComparison
import DelaunayDirect.MediumAngles.EndPaste

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p q : PhysState} {φ u : ℝ}

theorem lowerExit_antitone (φ u : ℝ) : AntitoneOn (lowerExit P φ u) (Icc (T M) (F M)) := by
  intro x hx y hy hxy
  exact (lowerExit_isGreatest P φ u hy).mono (lowerExit_isGreatest P φ u hx)
    (image_mono (Icc_subset_Icc_left hxy))

theorem upperExit_antitone (φ u : ℝ) : AntitoneOn (upperExit P φ u) (Icc (T M) (F M)) := by
  intro x hx y hy hxy
  exact (upperExit_isLeast P φ u hx).mono (upperExit_isLeast P φ u hy)
    (image_mono (Icc_subset_Icc_left (sub_le_sub_left hxy π)))

namespace CrossingSigns

variable (H : CrossingSigns M) (E : EndpointSigns M) (S : CentralSigns P)
include H E S

theorem correctedI_continuous : ContinuousMiddle M (correctedI P) := by
  intro X _ φ u t hφ hu ht hφm hum htm
  have hl := lowerExit_continuous P hφ hu ht htm
  have hi := H.I₀_continuous P E S hφ hu ht hφm hum htm
  have hr := upperExit_continuous P hφ hu ht htm
  exact ((hl.inf hr).sup (hi.inf (hl.sup hr))).congr
    fun x => (correctedI_trialPoint P (φ x) (u x) (htm x)).symm

theorem correctedK_continuous : ContinuousMiddle M (correctedK P) := by
  intro X _ φ u t hφ hu ht hφm hum htm
  have hi := H.correctedI_continuous P E S hφ hu ht hφm hum htm
  have hc : Continuous (fun x => P_pi2 - t x - M.C_circ * cos (t x) * sin (φ x)) := by
    fun_prop
  exact hc.add ((continuous_sin.comp ht).mul hi)

variable (N : FrozenSigns P) (U : RightEdgeSign P) (L : LeftEdgeSign M)
include N U L

theorem correctedI_trial_antitone (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    AntitoneOn (fun t => correctedI P (trialPoint φ u t)) (Icc (T M) (F M)) := by
  intro x hx y hy hxy
  dsimp only
  rw [correctedI_trialPoint P φ u hy, correctedI_trialPoint P φ u hx]
  exact median_mono (lowerExit_antitone P φ u hx hy hxy)
    (H.I₀_trial_antitone P E S N U L hφ hu hx hy hxy) (upperExit_antitone P φ u hx hy hxy)

theorem priceI_correctedK_trial_antitone (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    AntitoneOn (fun t => priceI M.C_circ (correctedK P) (trialPoint φ u t))
      (Icc (T M) (F M)) :=
  (H.correctedI_trial_antitone P E S N U L hφ hu).congr
    fun t ht => (priceI_correctedK P (p := trialPoint φ u t) ht).symm

theorem signed_correctedK_trial_le (hf : ClosedTrial p q) (hp : T M ≤ p.t) (hq : q.t ≤ F M) :
    priceI M.C_circ (signedPrice M.C_circ (correctedK P)) q ≤
      priceI M.C_circ (signedPrice M.C_circ (correctedK P)) p := by
  have ht := hf.2.2.2.1
  exact signed_trial_le_of_antitone (s := Icc (T M) (F M))
    (fun _ hφ _ hu => H.priceI_correctedK_trial_antitone P E S N U L hφ hu)
    hf ⟨hp, ht.trans hq⟩ ⟨hp.trans ht, hq⟩

end CrossingSigns

def fullK : PhysState → ℝ := signedPrice M.C_circ (withEnds P (correctedK P))

theorem fullK_reflect (p : PhysState) : fullK P (reflect p) = fullK P p :=
  signedPrice_reflect _ _

theorem fullK_supplement : SupplementOdd (fullK P) :=
  signedPrice_supplement _ (withEnds_supplement P (correctedK_supplement P))

theorem fullK_eq_fullK₀_of_end (ht : p.t ≤ T M ∨ F M ≤ p.t) : fullK P p = fullK₀ P p := by
  unfold fullK fullK₀
  rcases ht with ht | ht
  · rw [signed_withEnds_lower P ht, signed_withEnds_lower P ht]
  rw [signed_withEnds_upper P ht, signed_withEnds_upper P ht]

theorem fullK_zero (hp : p.IsClosedPriced) (ht : p.t = 0) :
    fullK P p = P_pi2 - M.C_circ * sin p.φ :=
  signedPrice_zero _ hp ht

theorem fullK_pi (hp : p.IsClosedPriced) (ht : p.t = π) :
    fullK P p = -P_pi2 + M.C_circ * sin p.φ :=
  signedPrice_pi _ hp ht

end

end DelaunayDirect.MediumAngles
