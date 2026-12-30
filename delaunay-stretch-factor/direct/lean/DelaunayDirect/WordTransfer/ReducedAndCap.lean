import DelaunayDirect.WordTransfer.CapFaces

namespace DelaunayDirect.WordTransfer

open DirectModel Interfaces Real

noncomputable section

theorem reduced_passes {C : ℝ} (K : TwoSignPrice C) (W : PhysWord) (hr : W.IsReduced) :
    W.PassesAt C := by
  let J (s : PhysState) := s.t - P_pi2 + K.K s
  apply passes_of_stepBounds J _ _ W
  · intro m hm hv
    have h := hr.2 m hm
    cases m with
    | face w s s' =>
      obtain ⟨_, hα, hs, hs'⟩ := h
      apply StepBound.face hv.1
      simp only [J, faceGain, hα, sub_self, abs_zero, sub_zero]
      linarith only [K.face_mono s s' hs hs' hv.2 hα]
    | trial w w' s s' =>
      exact StepBound.trial hv (K.trial_mono w w' s s' h.2.1 h.2.2 hv)
  · intro s hs
    simp only [J, hs.2.2.1, K.entry_val s hs, P_pi2]
    ring
  · intro s hs
    simp only [J, hs.2.2.1, K.exit_val s hs]
    ring

namespace Cap

variable {H : ℝ → ℝ → ℝ → ℝ → ℝ} {s s' : PhysState} {w w' : ℝ}

def expr (H : ℝ → ℝ → ℝ → ℝ → ℝ) (φ z a θ : ℝ) : ℝ :=
  let γ := arcsin (sin φ * cos θ + a * sin θ)
  let ψ := φ + z * sin θ
  (P_pi2 - θ - H γ φ θ ψ - U0_cap * cos θ * cos φ) / sin θ

def TrialMono (H : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ φ z a θ₁ θ₂, -P_pi2 < φ → φ < P_pi2 → |z| ≤ 1 → |a| < cos φ →
    0 < θ₁ → θ₁ ≤ θ₂ → θ₂ < π → expr H φ z a θ₁ ≤ expr H φ z a θ₂

theorem strict_trial_order (hf : FaceBounds H) :
    expr H 0 0 0 (π / 4) < expr H 0 0 0 (π - π / 4) := by
  have hπ := two_le_pi
  have hl := hf.entry 0 0 (π / 4) (by rw [sub_zero, abs_zero]; linarith)
    (by rw [add_zero, abs_zero]; linarith)
  have hr := hf.exit 0 0 (π - π / 4) (by rw [sub_zero, abs_zero]; linarith)
    (by rw [add_zero, abs_zero]; linarith)
  simp only [expr, sin_zero, cos_zero, zero_mul, add_zero, neg_zero, arcsin_zero, mul_one,
    cos_pi_sub, cos_pi_div_four, sin_pi_sub, P_pi2, U0_cap] at hl hr ⊢
  have hsin := sin_pos_of_pos_of_lt_pi (show 0 < π / 4 by linarith) (by linarith)
  have hsqrt : 7 / 5 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  exact (div_lt_div_iff_of_pos_right hsin).mpr (by linarith only [hl, hr, hπ, hsqrt])

private theorem index_eq {z a : ℝ} (hs : s.IsInterior) (hz : z * sin s.t = s.e)
    (ha : a * sin s.t = s.h - cos s.φ * cos s.t) :
    trialIndex U0_cap (price H) s = expr H (s.φ - P_pi2) z a (π - s.t) := by
  unfold trialIndex price expr
  rw [offset_interior hs, P_pi2, sin_sub_pi_div_two, cos_sub_pi_div_two,
    cos_pi_sub, sin_pi_sub, hz, ha, neg_mul_neg, add_sub_cancel,
    PhysState.alpha, show s.φ - π / 2 + s.e = s.φ + s.e - π / 2 by ring]
  ring

theorem trial (hmono : TrialMono H) (ht : IsTrialStep w w' s s') :
    trialIndex U0_cap (price H) s' ≤ trialIndex U0_cap (price H) s := by
  obtain ⟨_, hw', hs, hs', hφ, horder, hx, he, hh⟩ := ht
  have hp := sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1
  let z := s.e / sin s.t
  let a := (s.h - cos s.φ * cos s.t) / sin s.t
  have hz : z * sin s.t = s.e := div_mul_cancel₀ _ hp.ne'
  have ha : a * sin s.t = s.h - cos s.φ * cos s.t := div_mul_cancel₀ _ hp.ne'
  have transport {r y y' : ℝ} (hy : w * y = w' * y') (hr : r * sin s.t = y) :
      r * sin s'.t = y' := by
    apply mul_left_cancel₀ hw'.ne'
    rw [mul_left_comm w' r, ← hx, mul_left_comm r w, hr, hy]
  have hz' : |z| ≤ 1 := by
    unfold z
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact hs.2.2.2.2.1
  have ha' : |a| < cos (s.φ - P_pi2) := by
    obtain ⟨hlo, hhi⟩ := hs.2.2.2.2.2
    rw [cos_add] at hlo
    rw [cos_sub] at hhi
    unfold a P_pi2
    rw [cos_sub_pi_div_two, abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_lt]
    constructor <;> linarith only [hlo, hhi]
  rw [index_eq hs' (transport he hz) (transport hh ha), index_eq hs hz ha, ← hφ]
  refine hmono _ _ _ _ _ ?_ ?_ hz' ha' (sub_pos.mpr hs'.2.2.2.1)
    (sub_le_sub_left horder _) (sub_lt_self _ hs.2.2.1)
  · unfold P_pi2
    linarith only [hs.1]
  · unfold P_pi2
    linarith only [hs.2.1]

end Cap

theorem cap_U0_of_trial_mono {H : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : Cap.FaceBounds H) (ht : Cap.TrialMono H) (W : PhysWord) :
    W.PassesAt U0_cap := by
  apply passes_of_stepBounds (Cap.price H) (fun _ => Cap.price_entry) (fun _ => Cap.price_exit) W
  intro m _ hv
  cases m with
  | face w s s' => exact StepBound.face hv.1 (Cap.face hf hv.2)
  | trial w w' s s' => exact StepBound.trial hv (Cap.trial ht hv)

theorem cap_U0 (d : PreliminaryCap) (W : PhysWord) : W.PassesAt U0_cap :=
  cap_U0_of_trial_mono (Cap.faceBounds_of_cert d) d.hH_trial_mono W

theorem U0_cap_lt_eight_fifths : U0_cap < 8 / 5 := by norm_num [U0_cap]

theorem all_pass_of_reduction (hmin : MinimalFailureContract) (hsat : SaturationContract)
    (hcap : ∀ W : PhysWord, W.PassesAt U0_cap)
    {C : ℝ} (hlo : 159 / 100 ≤ C) (hhi : C ≤ 8 / 5) (K : TwoSignPrice C)
    (W : PhysWord) : W.PassesAt C := by
  by_contra hfail
  obtain ⟨W', hr, hfail'⟩ := hsat.saturation_reduction hmin hcap hlo hhi W hfail
  exact hfail' (reduced_passes K W' hr)

end

end DelaunayDirect.WordTransfer
