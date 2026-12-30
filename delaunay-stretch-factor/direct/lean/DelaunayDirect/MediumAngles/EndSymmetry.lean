import DelaunayDirect.MediumAngles.EndTrial
import DelaunayDirect.MediumAngles.TrialSymmetry

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p q : PhysState} {φ u : ℝ}

theorem closedPriced_e_zero_iff (hp : p.IsClosedPriced) :
    p.e = 0 ↔ p.t = 0 ∨ p.t = π := by
  rcases hp with ⟨_, _, ht, he, _⟩ | ⟨_, _, ht, he, _⟩ | ⟨_, _, h₀, hπ, he, _⟩
  · exact iff_of_true he (.inr ht)
  · exact iff_of_true he (.inl ht)
  · have hs := sin_pos_of_pos_of_lt_pi h₀ hπ
    exact iff_of_false (abs_pos.mp (hs.trans_eq he.symm)) (not_or.mpr ⟨h₀.ne', hπ.ne⟩)

theorem signedPrice_zero (C : ℝ) {K : PhysState → ℝ} (hp : p.IsClosedPriced) (ht : p.t = 0) :
    signedPrice C K p = P_pi2 - C * sin p.φ := by
  simp [signedPrice, (closedPriced_e_zero_iff hp).mpr (.inl ht), ht]

theorem signedPrice_pi (C : ℝ) {K : PhysState → ℝ} (hp : p.IsClosedPriced) (ht : p.t = π) :
    signedPrice C K p = -P_pi2 + C * sin p.φ := by
  simp [signedPrice, (closedPriced_e_zero_iff hp).mpr (.inr ht), ht]
  ring

theorem signed_KLower_nonneg (hp : p.IsClosedPriced) (ht : p.t ≤ T M) (he : 0 ≤ p.e) :
    signedPrice M.C_circ (KLower P) p = KLower P p := by
  rcases he.eq_or_lt with hz | hpos
  · have hπ : p.t < π := ht.trans_lt ((T_acute M).2.trans (half_lt_self pi_pos))
    have h₀ := ((closedPriced_e_zero_iff hp).mp hz.symm).resolve_right hπ.ne
    rw [signedPrice_zero _ hp h₀, KLower_zero P h₀]
  · simp [signedPrice, hpos.ne', hpos.not_gt]

theorem signed_KLower_nonpos (hp : p.IsClosedPriced) (ht : p.t ≤ T M) (he : p.e ≤ 0) :
    signedPrice M.C_circ (KLower P) p = KLower P (reflect p) := by
  rw [← signedPrice_reflect _ p]
  exact signed_KLower_nonneg P (reflect_closed hp) ht (neg_nonneg.mpr he)

def KUpper (p : PhysState) : ℝ := -KLower P (supplement p)

theorem KUpper_pi (ht : p.t = π) : KUpper P p = -P_pi2 + M.C_circ * sin p.φ := by
  rw [KUpper, KLower_zero P (show (supplement p).t = 0 from sub_eq_zero.mpr ht.symm)]
  dsimp only [supplement]
  ring

theorem KUpper_lt_pi (ht : p.t < π) :
    KUpper P p = -KEnd P p.φ (π - p.t) (-p.h) := by
  rw [KUpper, KLower_pos P (show 0 < (supplement p).t from sub_pos.mpr ht)]
  rfl

theorem signed_KUpper_supplement (p : PhysState) :
    signedPrice M.C_circ (KUpper P) p = -signedPrice M.C_circ (KLower P) (supplement p) := by
  unfold signedPrice KUpper
  rw [reflect_supplement, neg_ite, neg_ite]
  simp only [supplement, cos_pi_sub, neg_mul, neg_neg]
  rfl

theorem signed_KUpper_nonneg (hp : p.IsClosedPriced) (ht : F M ≤ p.t) (he : 0 ≤ p.e) :
    signedPrice M.C_circ (KUpper P) p = KUpper P p := by
  rw [signed_KUpper_supplement,
    signed_KLower_nonneg P (supplement_closed hp) (sub_le_comm.mp ht) he]
  rfl

theorem signed_KUpper_nonpos (hp : p.IsClosedPriced) (ht : F M ≤ p.t) (he : p.e ≤ 0) :
    signedPrice M.C_circ (KUpper P) p = KUpper P (reflect p) := by
  rw [← signedPrice_reflect _ p]
  exact signed_KUpper_nonneg P (reflect_closed hp) ht (neg_nonneg.mpr he)

theorem priceI_eq_neg_supplement (C : ℝ) {K K' : PhysState → ℝ}
    (hk : K' p = -K (supplement p)) : priceI C K' p = -priceI C K (supplement p) := by
  rw [priceI, priceI, hk]
  simp only [supplement, P_pi2, cos_pi_sub, sin_pi_sub]
  ring

theorem signed_IUpper_supplement (p : PhysState) :
    priceI M.C_circ (signedPrice M.C_circ (KUpper P)) p =
      -priceI M.C_circ (signedPrice M.C_circ (KLower P)) (supplement p) :=
  priceI_eq_neg_supplement _ (signed_KUpper_supplement P p)

theorem signed_KLower_trial_le (hf : ClosedTrial p q) (hq : q.t ≤ T M) :
    priceI M.C_circ (signedPrice M.C_circ (KLower P)) q ≤
      priceI M.C_circ (signedPrice M.C_circ (KLower P)) p := by
  have hp := hf.2.2.1
  have ht := hf.2.2.2.1
  exact signed_trial_le_of_antitone (s := Ioc 0 (T M))
    (fun _ hφ _ hu => KLower_trial_antitone P hφ hu)
    hf ⟨hp, ht.trans hq⟩ ⟨hp.trans_le ht, hq⟩

theorem KUpper_trial_antitone (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) :
    AntitoneOn (fun t => priceI M.C_circ (KUpper P) (trialPoint φ u t)) (Ico (F M) π) := by
  have hs : MapsTo (fun t => π - t) (Ico (F M) π) (Ioc 0 (T M)) :=
    fun _ ht => ⟨sub_pos.mpr ht.2, sub_le_comm.mp ht.1⟩
  have hi (p : PhysState) :
      priceI M.C_circ (KUpper P) p = -priceI M.C_circ (KLower P) (supplement p) :=
    priceI_eq_neg_supplement _ rfl
  intro x hx y hy hxy
  dsimp only
  rw [hi, hi, neg_le_neg_iff, supplement_trialPoint, supplement_trialPoint]
  exact KLower_trial_antitone P hφ ((abs_neg u).trans_le hu) (hs hy) (hs hx)
    (sub_le_sub_left hxy π)

theorem signed_KUpper_trial_le (hf : ClosedTrial p q) (hp : F M ≤ p.t) :
    priceI M.C_circ (signedPrice M.C_circ (KUpper P)) q ≤
      priceI M.C_circ (signedPrice M.C_circ (KUpper P)) p := by
  rw [signed_IUpper_supplement, signed_IUpper_supplement, neg_le_neg_iff]
  exact signed_KLower_trial_le P (supplement_trial hf) (sub_le_comm.mp hp)

section

variable {X : Type*} [TopologicalSpace X] {p : X → PhysState} {s : Set X}

theorem signed_KLower_continuous
    (hφ : Continuous (fun x => (p x).φ)) (ht : Continuous (fun x => (p x).t))
    (he : Continuous (fun x => (p x).e)) (hh : Continuous (fun x => (p x).h))
    (hc : ∀ x, (p x).IsClosedPriced) (hT : ∀ x, (p x).t ≤ T M) :
    Continuous (fun x => signedPrice M.C_circ (KLower P) (p x)) := by
  let e := fun x => (p x).e
  rw [← continuousOn_univ, ← preimage_univ (f := e), ← Iic_union_Ici (a := 0), preimage_union]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Iic.preimage he) (isClosed_Ici.preimage he)
  · have hr := KLower_continuousOn P (p := fun x => reflect (p x)) (s := e ⁻¹' Iic 0)
      (continuousOn_const.sub hφ.continuousOn) ht.continuousOn hh.continuousOn.neg
      (fun x _ => ((closedPriced_iff _).mp (reflect_closed (hc x))).1) (fun x _ => hT x)
    exact hr.congr fun x hx => signed_KLower_nonpos P (hc x) (hT x) hx
  · have hl := KLower_continuousOn P (p := p) (s := e ⁻¹' Ici 0)
      hφ.continuousOn ht.continuousOn hh.continuousOn
      (fun x _ => ((closedPriced_iff _).mp (hc x)).1) (fun x _ => hT x)
    exact hl.congr fun x hx => signed_KLower_nonneg P (hc x) (hT x) hx

theorem signed_KLower_continuousOn
    (hφ : ContinuousOn (fun x => (p x).φ) s) (ht : ContinuousOn (fun x => (p x).t) s)
    (he : ContinuousOn (fun x => (p x).e) s) (hh : ContinuousOn (fun x => (p x).h) s)
    (hc : ∀ x ∈ s, (p x).IsClosedPriced) (hT : ∀ x ∈ s, (p x).t ≤ T M) :
    ContinuousOn (fun x => signedPrice M.C_circ (KLower P) (p x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact signed_KLower_continuous P (p := s.domRestrict p)
    hφ.domRestrict ht.domRestrict he.domRestrict hh.domRestrict
    (fun x => hc x x.property) (fun x => hT x x.property)

theorem signed_KUpper_continuous
    (hφ : Continuous (fun x => (p x).φ)) (ht : Continuous (fun x => (p x).t))
    (he : Continuous (fun x => (p x).e)) (hh : Continuous (fun x => (p x).h))
    (hc : ∀ x, (p x).IsClosedPriced) (hF : ∀ x, F M ≤ (p x).t) :
    Continuous (fun x => signedPrice M.C_circ (KUpper P) (p x)) := by
  have hl := signed_KLower_continuous P (p := fun x => supplement (p x)) hφ
    (continuous_const.sub ht) he hh.neg (fun x => supplement_closed (hc x))
    (fun x => sub_le_comm.mp (hF x))
  exact hl.neg.congr fun x => (signed_KUpper_supplement P (p x)).symm

theorem signed_KUpper_continuousOn
    (hφ : ContinuousOn (fun x => (p x).φ) s) (ht : ContinuousOn (fun x => (p x).t) s)
    (he : ContinuousOn (fun x => (p x).e) s) (hh : ContinuousOn (fun x => (p x).h) s)
    (hc : ∀ x ∈ s, (p x).IsClosedPriced) (hF : ∀ x ∈ s, F M ≤ (p x).t) :
    ContinuousOn (fun x => signedPrice M.C_circ (KUpper P) (p x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact signed_KUpper_continuous P (p := s.domRestrict p)
    hφ.domRestrict ht.domRestrict he.domRestrict hh.domRestrict
    (fun x => hc x x.property) (fun x => hF x x.property)

end

end

end DelaunayDirect.MediumAngles
