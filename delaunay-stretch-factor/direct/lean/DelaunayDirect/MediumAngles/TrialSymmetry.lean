import DelaunayDirect.MediumAngles.TrialSupport
import DelaunayDirect.MediumAngles.PolynomialFace

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {φ u : ℝ} {p q : PhysState}

theorem trialHeight_supplement (φ u t : ℝ) :
    trialHeight φ (-u) (π - t) = -trialHeight φ u t := by
  rw [trialHeight, trialHeight, cos_pi_sub, sin_pi_sub]
  ring

@[simp] theorem supplement_trialPoint (φ u t : ℝ) :
    supplement (trialPoint φ u t) = trialPoint φ (-u) (π - t) := by
  simp only [supplement, trialPoint, sin_pi_sub, trialHeight_supplement]

theorem trialPoint_eq (he : p.e = sin p.t) (hs : sin p.t ≠ 0) :
    trialPoint p.φ (trialU p) p.t = p := by
  rw [trialPoint, trialHeight, height_trialU hs, ← he]

theorem signed_trial_le_of_antitone {C : ℝ} {K : PhysState → ℝ} {s : Set ℝ}
    (hm : ∀ φ ∈ Icc 0 π, ∀ u, |u| ≤ sin φ →
      AntitoneOn (fun t => priceI C K (trialPoint φ u t)) s)
    (hf : ClosedTrial p q) (hp : p.t ∈ s) (hq : q.t ∈ s) :
    priceI C (signedPrice C K) q ≤ priceI C (signedPrice C K) p := by
  have pos {x y : PhysState} (h : ClosedTrial x y) (hx : x.t ∈ s) (hy : y.t ∈ s)
      (ex : 0 < x.e) : priceI C (signedPrice C K) y ≤ priceI C (signedPrice C K) x := by
    obtain ⟨hx', hy', h₀, hxy, hπ, hφ, hz, hu⟩ := h
    have sx := sin_pos_of_pos_of_lt_pi h₀ (hxy.trans_lt hπ)
    have sy := sin_pos_of_pos_of_lt_pi (h₀.trans_le hxy) hπ
    have ey : 0 < y.e := (div_pos_iff_of_pos_right sy).mp ((div_pos ex sx).trans_eq hz)
    obtain ⟨hc, he⟩ := (closedPriced_iff x).mp hx'
    have eqx := trialPoint_eq ((abs_of_pos ex).symm.trans he) sx.ne'
    have eqy := trialPoint_eq ((abs_of_pos ey).symm.trans ((closedPriced_iff y).mp hy').2) sy.ne'
    have hle := hm _ hc.1 _ (abs_trialU_le hc sx) hx hy hxy
    dsimp only at hle
    rw [eqx, hφ, hu, eqy] at hle
    simpa only [priceI, signedPrice, ex.ne', ey.ne', ex.not_gt, ey.not_gt, ↓reduceIte] using hle
  have hs := sin_pos_of_pos_of_lt_pi hf.2.2.1 (hf.2.2.2.1.trans_lt hf.2.2.2.2.1)
  have he : p.e ≠ 0 := abs_pos.mp (hs.trans_eq ((closedPriced_iff p).mp hf.1).2.symm)
  rcases he.lt_or_gt with h | h
  · rw [← priceI_reflect C p, ← priceI_reflect C q]
    exact pos (reflect_trial hf) hp hq (neg_pos.mpr h)
  exact pos hf hp hq h

theorem antitoneOn_trial_supplement {I : PhysState → ℝ} (hi : SupplementOdd I)
    {s s' : Set ℝ} (hs : MapsTo (fun t => π - t) s s')
    (hm : AntitoneOn (fun t => I (trialPoint φ (-u) t)) s') :
    AntitoneOn (fun t => I (trialPoint φ u t)) s := by
  intro x hx y hy hxy
  have h := hm (hs hy) (hs hx) (sub_le_sub_left hxy π)
  dsimp only at h
  rwa [← supplement_trialPoint, ← supplement_trialPoint, hi, hi, neg_le_neg_iff] at h

end

end DelaunayDirect.MediumAngles
