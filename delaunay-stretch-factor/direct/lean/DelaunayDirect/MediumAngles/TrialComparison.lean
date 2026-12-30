import DelaunayDirect.MediumAngles.TrialLower

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u t : ℝ} {p q : PhysState}

theorem antitoneOn_Icc_glue {f : ℝ → ℝ} {a c e : ℝ} (hl : a ≤ c) (hr : c ≤ e)
    (h₁ : AntitoneOn f (Icc a c)) (h₂ : AntitoneOn f (Icc c e)) :
    AntitoneOn f (Icc a e) := by
  rw [← Icc_union_Icc_eq_Icc hl hr]
  exact h₁.union_right h₂ (isGreatest_Icc hl) (isLeast_Icc hr)

namespace CrossingSigns

variable (H : CrossingSigns M) (E : EndpointSigns M) (S : CentralSigns P)
  (N : FrozenSigns P) (U : RightEdgeSign P) (L : LeftEdgeSign M)
include H

theorem WTrial_continuous (φ u : ℝ) : ContinuousOn (WTrial P φ u) (Ioo 0 π) := by
  have hh : Continuous (trialHeight φ u) := by unfold trialHeight; fun_prop
  have ha : Continuous (fun t => φ + sin t) := continuous_const.add continuous_sin
  have hw := H.W_continuous P continuous_id' ha hh
  have hn : Continuous (fun t => t - P_pi2 + W P t (φ + sin t) (trialHeight φ u t) +
      M.C_circ * cos t * sin φ) := by fun_prop
  exact hn.continuousOn.div continuous_sin.continuousOn
    fun _ ht => (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'

include E S in
theorem K₀_continuous {X : Type*} [TopologicalSpace X] {φ u t : X → ℝ}
    (hφ : Continuous φ) (hu : Continuous u) (ht : Continuous t)
    (hφm : ∀ x, φ x ∈ Icc 0 π) (hum : ∀ x, |u x| ≤ sin (φ x))
    (htm : ∀ x, t x ∈ Icc (T M) (F M)) :
    Continuous (fun x => K₀ P (trialPoint (φ x) (u x) (t x))) := by
  have hp (x : X) := trialPoint_closed (hφm x) (hum x)
    (Ioo_subset_Icc_self (middle_subset_open M (htm x)))
  have ha : Continuous (fun x => φ x + sin (t x)) := by fun_prop
  have hh : Continuous (fun x => trialHeight (φ x) (u x) (t x)) := by
    unfold trialHeight
    fun_prop
  have hw := H.W_continuous P ht ha hh
  have hv := (H.W_continuous P (continuous_const.sub ht) ha hh.neg (t := fun x => π - t x)).neg
  have hd : Continuous (fun x => D (φ x) (u x)) := by unfold D; fun_prop
  have hm : Continuous (fun x => P_pi2 - t x - M.C_circ * cos (t x) * sin (φ x) +
      sin (t x) * D (φ x) (u x)) := by fun_prop
  have hc := (hw.inf hv).sup (hm.inf (hw.sup hv))
  have cover : Iic (b M) ∪ (Icc (b M) (π - b M) ∪ Ici (π - b M)) = univ := by
    rw [Icc_union_Ici_eq_Ici (b_le_supplement M), Iic_union_Ici]
  rw [← continuousOn_univ, ← preimage_univ (f := t), ← cover, preimage_union, preimage_union]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_Icc.preimage ht) (isClosed_Ici.preimage ht)) (isClosed_Iic.preimage ht)
    ((isClosed_Icc.preimage ht).union (isClosed_Ici.preimage ht))
  · exact hw.continuousOn.congr fun x hx => H.K₀_lower P E S (hp x) rfl hx
  · apply hc.continuousOn.congr
    intro x hx
    dsimp only
    rw [K₀_central P (p := trialPoint (φ x) (u x) (t x)) hx,
      polynomialK_trialPoint _ _ _ (middle_sin_pos (htm x)).ne']
    rfl
  · exact hv.continuousOn.congr fun x hx => H.K₀_upper P E S (hp x) rfl hx

include E S in
theorem I₀_continuous {X : Type*} [TopologicalSpace X] {φ u t : X → ℝ}
    (hφ : Continuous φ) (hu : Continuous u) (ht : Continuous t)
    (hφm : ∀ x, φ x ∈ Icc 0 π) (hum : ∀ x, |u x| ≤ sin (φ x))
    (htm : ∀ x, t x ∈ Icc (T M) (F M)) :
    Continuous (fun x => I₀ P (trialPoint (φ x) (u x) (t x))) := by
  have hk := H.K₀_continuous P E S hφ hu ht hφm hum htm
  have hn : Continuous (fun x => t x - P_pi2 + K₀ P (trialPoint (φ x) (u x) (t x)) +
      M.C_circ * cos (t x) * sin (φ x)) := by fun_prop
  exact hn.div (continuous_sin.comp ht) (fun x => (middle_sin_pos (htm x)).ne')

include E S in
theorem I₀_trial_continuous (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    ContinuousOn (fun t => I₀ P (trialPoint φ u t)) (Icc (T M) (F M)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact H.I₀_continuous P E S continuous_const continuous_const continuous_subtypeVal
    (fun _ => hφ) (fun _ => hu) (fun x => x.property)

include N U

theorem WTrial_antitone (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    AntitoneOn (WTrial P φ u) (Icc (T M) (b M)) := by
  have hsub := Icc_subset_Ioo (T_acute M).1 ((b_lt_P M).trans (half_lt_self pi_pos))
  refine antitoneOn_of_upperRight ((H.WTrial_continuous P φ u).mono hsub) ?_
  intro t ht
  exact H.WTrial_limsup_nonpos_le_P P N U hφ hu ⟨ht.1, (ht.2.trans (b_lt_P M)).le⟩

include E S in
theorem I₀_trial_antitone_lower (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    AntitoneOn (fun t => I₀ P (trialPoint φ u t)) (Icc (T M) (b M)) := by
  apply (H.WTrial_antitone P N U hφ hu).congr
  intro t ht
  have hp := trialPoint_closed hφ hu
    ⟨(T_acute M).1.le.trans ht.1, ht.2.trans ((b_lt_P M).trans (half_lt_self pi_pos)).le⟩
  dsimp only
  rw [WTrial, I₀, priceI, priceI, H.K₀_lower P E S hp rfl ht.2]
  rfl

include E L

theorem I₀_trial_antitone_above (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) {x y : ℝ}
    (hc : Icc x y ⊆ Icc (b M) (π - b M))
    (hd : ∀ t ∈ Icc x y, D φ u < I₀ P (trialPoint φ u t)) :
    AntitoneOn (fun t => I₀ P (trialPoint φ u t)) (Icc x y) := by
  have hw (t : ℝ) (ht : t ∈ Icc x y) := H.WTrial_of_D_lt_I₀ P E N U L hφ hu (hc ht) (hd t ht)
  have hsub := hc.trans (Icc_subset_Ioo (b_pos M) (sub_lt_self _ (b_pos M)))
  have hm := antitoneOn_of_upperRight ((H.WTrial_continuous P φ u).mono hsub)
    fun t ht => (hw t (Ico_subset_Icc_self ht)).2
  exact hm.congr fun t ht => (hw t ht).1.symm

theorem I₀_trial_antitone_below (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) {x y : ℝ}
    (hc : Icc x y ⊆ Icc (b M) (π - b M))
    (hd : ∀ t ∈ Icc x y, I₀ P (trialPoint φ u t) < D φ u) :
    AntitoneOn (fun t => I₀ P (trialPoint φ u t)) (Icc x y) := by
  have rev {t : ℝ} (ht : t ∈ Icc (π - y) (π - x)) : π - t ∈ Icc x y :=
    ⟨le_sub_comm.mp ht.2, sub_le_comm.mp ht.1⟩
  refine antitoneOn_trial_supplement (I₀_supplement P) (s' := Icc (π - y) (π - x))
    (fun _ ht => ⟨sub_le_sub_left ht.2 _, sub_le_sub_left ht.1 _⟩)
    (H.I₀_trial_antitone_above P E N U L hφ ((abs_neg u).trans_le hu) ?_ ?_)
  · intro t ht
    have h := hc (rev ht)
    exact ⟨(sub_le_sub_iff_left π).mp h.2, le_sub_comm.mp h.1⟩
  · intro t ht
    have h := neg_lt_neg (hd _ (rev ht))
    rwa [← I₀_supplement P, supplement_trialPoint, sub_sub_cancel, ← D_neg] at h

include S

theorem I₀_trial_antitone_central (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    AntitoneOn (fun t => I₀ P (trialPoint φ u t)) (Icc (b M) (π - b M)) := by
  let f := fun t => I₀ P (trialPoint φ u t)
  have hc : ContinuousOn f (Icc (b M) (π - b M)) :=
    (H.I₀_trial_continuous P E S hφ hu).mono
      (Icc_subset_Icc H.T_lt_b.le (sub_le_sub_left H.T_lt_b.le π))
  refine antitoneOn_glue (s := {t | f t = D φ u}) hc ?_ ?_
  · intro x hx y hy _
    exact ((show f y = D φ u from hy.2).trans (Eq.symm hx.2)).le
  intro a ha c hc' hgap x hx y hy hxy
  have hsub : Ioo a c ⊆ Icc (b M) (π - b M) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc ha.1 hc'.2)
  have hn : ∀ t ∈ Ioo a c, f t ≠ D φ u := fun _ ht => disjoint_left.mp hgap ht
  have hseg := Icc_subset_Ioo hx.1 hy.2
  have hx' := left_mem_Icc.mpr hxy
  have hy' := right_mem_Icc.mpr hxy
  rcases isPreconnected_Ioo.mapsTo_Ioi_or_Iio (hc.mono hsub) hn with hd | hd
  · exact H.I₀_trial_antitone_above P E N U L hφ hu (hseg.trans hsub)
      (fun _ ht => hd (hseg ht)) hx' hy' hxy
  · exact H.I₀_trial_antitone_below P E N U L hφ hu (hseg.trans hsub)
      (fun _ ht => hd (hseg ht)) hx' hy' hxy

theorem I₀_trial_antitone (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    AntitoneOn (fun t => I₀ P (trialPoint φ u t)) (Icc (T M) (F M)) := by
  have hb := b_le_supplement M
  have hf : π - b M ≤ F M := sub_le_sub_left H.T_lt_b.le π
  refine antitoneOn_Icc_glue H.T_lt_b.le (hb.trans hf)
    (H.I₀_trial_antitone_lower P E S N U hφ hu)
    (antitoneOn_Icc_glue hb hf (H.I₀_trial_antitone_central P E S N U L hφ hu) ?_)
  exact antitoneOn_trial_supplement (I₀_supplement P) (s' := Icc (T M) (b M))
    (fun _ ht => ⟨le_sub_comm.mp ht.2, sub_le_comm.mp ht.1⟩)
    (H.I₀_trial_antitone_lower P E S N U hφ ((abs_neg u).trans_le hu))

theorem signed_I₀_trial_le (hf : ClosedTrial p q) (hp : T M ≤ p.t) (hq : q.t ≤ F M) :
    priceI M.C_circ (signedPrice M.C_circ (K₀ P)) q ≤
      priceI M.C_circ (signedPrice M.C_circ (K₀ P)) p := by
  have ht := hf.2.2.2.1
  exact signed_trial_le_of_antitone (s := Icc (T M) (F M))
    (fun _ hφ _ hu => H.I₀_trial_antitone P E S N U L hφ hu)
    hf ⟨hp, ht.trans hq⟩ ⟨hp.trans ht, hq⟩

end CrossingSigns

end

end DelaunayDirect.MediumAngles
