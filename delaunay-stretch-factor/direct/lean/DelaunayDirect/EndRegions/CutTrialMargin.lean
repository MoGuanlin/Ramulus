import DelaunayDirect.EndRegions.CutTrialStrict

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M)

namespace Cut

def trialBox : Set (ℝ × ℝ × ℝ) := Icc 0 π ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1

lemma mem_trialBox_iff {p : ℝ × ℝ × ℝ} :
    p ∈ trialBox ↔ IsTrialData p.1 p.2.1 p.2.2 :=
  ⟨fun hp => ⟨hp.1, hp.2.1, hp.2.2⟩, fun hp => ⟨hp.hφ, hp.hz, hp.hω⟩⟩

lemma isCompact_trialBox : IsCompact trialBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma exists_min_trialBox {g : ℝ → ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun p => g p.1 p.2.1 p.2.2) trialBox) :
    ∃ φ z ω, IsTrialData φ z ω ∧
      ∀ ⦃φ' z' ω'⦄, IsTrialData φ' z' ω' → g φ z ω ≤ g φ' z' ω' := by
  have hne : trialBox.Nonempty :=
    ⟨(0, 1, 1), left_mem_Icc.mpr pi_pos.le, right_mem_Icc.mpr (by norm_num),
      right_mem_Icc.mpr (by norm_num)⟩
  obtain ⟨p, hp, hmin⟩ := isCompact_trialBox.exists_isMinOn hne hc
  refine ⟨_, _, _, mem_trialBox_iff.mp hp, ?_⟩
  intro φ z ω h
  exact hmin (show (φ, z, ω) ∈ trialBox from ⟨h.hφ, h.hz, h.hω⟩)

lemma Iend_trialPoint (φ z ω t : ℝ) : Iend P (trialPoint φ z ω t) =
    (t - P_pi2 + Kend P (trialPoint φ z ω t) + M.C_circ * cos t * sin φ) / sin t := rfl

lemma Iend_continuousOn_trialBox {t : ℝ} (ht : t ∈ Icc 0 π)
    (he : t ≤ T M ∨ F M ≤ t) (hs : 0 < sin t) :
    ContinuousOn (fun p => Iend P (trialPoint p.1 p.2.1 p.2.2 t)) trialBox := by
  let f := fun p : ℝ × ℝ × ℝ => coordsOfState (trialPoint p.1 p.2.1 p.2.2 t)
  have hc : Continuous f := by
    unfold f coordsOfState trialPoint
    fun_prop
  have hm : MapsTo f trialBox (endDomain M) :=
    fun _ hp => mem_endDomain_iff.mpr ⟨(mem_trialBox_iff.mp hp).closed ht, he⟩
  have hk := (Kend_continuousOn P).comp' hc.continuousOn hm
  simp only [Function.comp_apply, f, stateOfCoords_coordsOfState] at hk
  simp only [Iend_trialPoint]
  exact ((continuousOn_const.add hk).add (continuousOn_const.mul
    (continuous_sin.comp continuous_fst).continuousOn)).div continuousOn_const (fun _ _ => hs.ne')

theorem trialGain_continuousOn :
    ContinuousOn (fun p => trialGain P p.1 p.2.1 p.2.2) trialBox := by
  have ha := sin_pos_on_cap (T_mem_cap M)
  have hf : 0 < sin (F M) := by rw [F, sin_pi_sub]; exact ha
  have ht := (T_mem_cap M).1
  obtain ⟨_, htf, hπ⟩ := cuts M
  exact (Iend_continuousOn_trialBox P ⟨ht.le, (htf.trans hπ).le⟩ (.inl le_rfl) ha).sub
    (Iend_continuousOn_trialBox P ⟨(ht.trans htf).le, hπ.le⟩ (.inr le_rfl) hf)

def TrialMargin (P : ProfileBounds M) (γ : ℝ) : Prop :=
  ∀ ⦃s r : PhysState⦄, IsClosedTrial s r → s.t = T M → r.t = F M →
    γ ≤ Iend P s - Iend P r

lemma trialMargin_iff {γ : ℝ} : TrialMargin P γ ↔
    ∀ ⦃φ z ω : ℝ⦄, IsTrialData φ z ω → γ ≤ trialGain P φ z ω := by
  constructor
  · intro h φ z ω hp
    exact h (.mk hp (T_mem_cap M).1 (cuts M).2.1.le (cuts M).2.2) rfl rfl
  intro h s r htr hs hr
  cases htr with
  | @mk φ z ω a b hp _ _ _ =>
    change a = T M at hs
    change b = F M at hr
    subst a b
    exact h hp

lemma TrialMargin.mono {P : ProfileBounds M} {γ δ : ℝ}
    (h : TrialMargin P γ) (hle : δ ≤ γ) : TrialMargin P δ :=
  fun _ _ htr hs hr => hle.trans (h htr hs hr)

theorem trialGain_min :
    ∃ φ z ω, IsTrialData φ z ω ∧ 0 < trialGain P φ z ω ∧ TrialMargin P (trialGain P φ z ω) := by
  obtain ⟨φ, z, ω, hp, hmin⟩ := exists_min_trialBox (g := trialGain P) (trialGain_continuousOn P)
  exact ⟨φ, z, ω, hp, trialGain_pos P hp, (trialMargin_iff P).mpr hmin⟩

end Cut

theorem Iend_cut_margin : ∃ γ > 0, Cut.TrialMargin P γ := by
  obtain ⟨_, _, _, _, hg, hm⟩ := Cut.trialGain_min P
  exact ⟨_, hg, hm⟩

end DelaunayDirect.EndRegions
