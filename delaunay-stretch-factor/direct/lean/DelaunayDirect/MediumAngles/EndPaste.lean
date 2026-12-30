import DelaunayDirect.MediumAngles.CentralFace
import DelaunayDirect.MediumAngles.EndFace

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {K : PhysState → ℝ}
  {p q : PhysState} {φ u : ℝ}

def withEnds (K : PhysState → ℝ) (p : PhysState) : ℝ :=
  if p.t ≤ T M then KLower P p else if F M ≤ p.t then KUpper P p else K p

structure MatchesEnds (K : PhysState → ℝ) : Prop where
  lower : ∀ {p : PhysState}, p.IsClosedPriced → p.e = sin p.t → p.t = T M → K p = KLower P p
  upper : ∀ {p : PhysState}, p.IsClosedPriced → p.e = sin p.t → p.t = F M → K p = KUpper P p

theorem CrossingSigns.K₀_matchesEnds (H : CrossingSigns M) : MatchesEnds P (K₀ P) where
  lower := by
    intro p _ he ht
    rw [H.K₀_T P he ht, KLower_pos P ((T_acute M).1.trans_eq ht.symm), ht]
  upper := by
    intro p _ he ht
    have hπ : p.t < π := ht.trans_lt (sub_lt_self _ (T_acute M).1)
    rw [H.K₀_F P he ht, KUpper_lt_pi P hπ, ht, F, sub_sub_cancel]

theorem withEnds_lower (ht : p.t ≤ T M) : withEnds P K p = KLower P p :=
  ite_eq_left ht

theorem withEnds_upper (ht : F M ≤ p.t) : withEnds P K p = KUpper P p := by
  rw [withEnds, ite_eq_right ((T_lt_F M).trans_le ht).not_ge, ite_eq_left ht]

theorem withEnds_supplement (hk : SupplementOdd K) : SupplementOdd (withEnds P K) := by
  intro p
  rcases le_or_gt p.t (T M) with hl | hl
  · rw [withEnds_lower P hl, withEnds_upper P (p := supplement p) (sub_le_sub_left hl π),
      KUpper, supplement_supplement]
  rcases le_or_gt (F M) p.t with hr | hr
  · rw [withEnds_upper P hr, withEnds_lower P (p := supplement p) (sub_le_comm.mp hr),
      KUpper, neg_neg]
  have hl' : T M < (supplement p).t := lt_sub_comm.mp hr
  have hr' : (supplement p).t < F M := sub_lt_sub_left hl π
  simp only [withEnds, hl.not_ge, hr.not_ge, hl'.not_ge, hr'.not_ge, ↓reduceIte, hk p]

theorem signed_withEnds_lower (ht : p.t ≤ T M) :
    signedPrice M.C_circ (withEnds P K) p = signedPrice M.C_circ (KLower P) p := by
  unfold signedPrice
  rw [withEnds_lower P ht, withEnds_lower P (p := reflect p) ht]

theorem signed_withEnds_upper (ht : F M ≤ p.t) :
    signedPrice M.C_circ (withEnds P K) p = signedPrice M.C_circ (KUpper P) p := by
  unfold signedPrice
  rw [withEnds_upper P ht, withEnds_upper P (p := reflect p) ht]

theorem signed_withEnds_nonneg (hp : p.IsClosedPriced) (he : 0 ≤ p.e) :
    signedPrice M.C_circ (withEnds P K) p = withEnds P K p := by
  rcases he.eq_or_lt with hz | hpos
  · rcases (closedPriced_e_zero_iff hp).mp hz.symm with h | h
    · have ht := h.trans_le (T_acute M).1.le
      rw [signed_withEnds_lower P ht, signed_KLower_nonneg P hp ht he, withEnds_lower P ht]
    · have ht : F M ≤ p.t := (sub_le_self π (T_acute M).1.le).trans_eq h.symm
      rw [signed_withEnds_upper P ht, signed_KUpper_nonneg P hp ht he, withEnds_upper P ht]
  simp [signedPrice, hpos.ne', he.not_gt]

namespace MatchesEnds

variable {P} (hK : MatchesEnds P K)
include hK

theorem congr {K' : PhysState → ℝ}
    (heq : ∀ {p : PhysState}, p.IsClosedPriced → p.e = sin p.t →
      p.t = T M ∨ p.t = F M → K' p = K p) : MatchesEnds P K' where
  lower := fun hp he ht => (heq hp he (.inl ht)).trans (hK.lower hp he ht)
  upper := fun hp he ht => (heq hp he (.inr ht)).trans (hK.upper hp he ht)

theorem middle (hp : p.IsClosedPriced) (he : p.e = sin p.t) (ht : p.t ∈ Icc (T M) (F M)) :
    withEnds P K p = K p := by
  unfold withEnds
  split_ifs with hl hr
  · exact (hK.lower hp he (le_antisymm hl ht.1)).symm
  · exact (hK.upper hp he (le_antisymm ht.2 hr)).symm
  · rfl

theorem signed_middle (hp : p.IsClosedPriced) (ht : p.t ∈ Icc (T M) (F M)) :
    signedPrice M.C_circ (withEnds P K) p = signedPrice M.C_circ K p := by
  have pos {x : PhysState} (hx : x.IsClosedPriced) (hx' : x.t ∈ Icc (T M) (F M))
      (he : 0 ≤ x.e) : signedPrice M.C_circ (withEnds P K) x = signedPrice M.C_circ K x := by
    unfold signedPrice
    rw [ite_eq_right he.not_gt, ite_eq_right he.not_gt, hK.middle hx (e_eq_sin_of_nonneg hx he) hx']
  rcases le_total 0 p.e with he | he
  · exact pos hp ht he
  rw [← signedPrice_reflect _ p, ← signedPrice_reflect _ (K := K) p]
  exact pos (reflect_closed hp) ht (neg_nonneg.mpr he)

theorem face_mono {α h : ℝ}
    (hm : MonotoneOn (fun t => K (facePoint α h t)) (Icc (T M) (F M) ∩ faceTimes α h)) :
    MonotoneOn (fun t => withEnds P K (facePoint α h t)) (Icc 0 π ∩ faceTimes α h) := by
  have hs := faceTimes_ordConnected α h
  refine monotoneOn_inter_glue (c := T M) hs ?_ (monotoneOn_inter_glue (c := F M) hs ?_ ?_)
  · exact (KLower_face_mono P α h).congr fun _ ht => (withEnds_lower P ht.1.2).symm
  · exact hm.congr fun _ ht => (hK.middle (facePoint_closed ht.2) rfl ht.1).symm
  · exact (KUpper_face_mono P α h).congr fun _ ht => (withEnds_upper P ht.1.1).symm

theorem signed_face_le
    (hm : ∀ α h, MonotoneOn (fun t => K (facePoint α h t)) (Icc (T M) (F M) ∩ faceTimes α h))
    (hf : ClosedFace p q) (he : 0 ≤ p.e * q.e) :
    signedPrice M.C_circ (withEnds P K) q ≤ signedPrice M.C_circ (withEnds P K) p :=
  signed_face_le_of_mono (fun α h => hK.face_mono (hm α h))
    (fun hp _ => signed_withEnds_nonneg P hp) hf
    ((closedPriced_iff p).mp hf.1).1.2.1.2 ((closedPriced_iff q).mp hf.2.1).1.2.1.1 he

theorem trial_antitone (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ)
    (hm : AntitoneOn (fun t => priceI M.C_circ K (trialPoint φ u t)) (Icc (T M) (F M))) :
    AntitoneOn (fun t => priceI M.C_circ (withEnds P K) (trialPoint φ u t)) (Ioo 0 π) := by
  have h₀ := (T_acute M).1
  have hπ : F M < π := sub_lt_self _ h₀
  have hF := h₀.trans (T_lt_F M)
  rw [← Ioc_union_Ico_eq_Ioo hF hπ]
  refine AntitoneOn.union_right ?_ ?_ (isGreatest_Ioc hF) (isLeast_Ico hπ)
  · rw [← Ioc_union_Icc_eq_Ioc h₀ (T_lt_F M).le]
    refine AntitoneOn.union_right ?_ ?_ (isGreatest_Ioc h₀) (isLeast_Icc (T_lt_F M).le)
    · apply (KLower_trial_antitone P hφ hu).congr
      intro t ht
      dsimp only
      rw [priceI, priceI, withEnds_lower P (p := trialPoint φ u t) ht.2]
    · apply hm.congr
      intro t ht
      have hc := trialPoint_closed hφ hu (Ioo_subset_Icc_self (middle_subset_open M ht))
      dsimp only
      rw [priceI, priceI, hK.middle hc rfl ht]
  · apply (KUpper_trial_antitone P hφ hu).congr
    intro t ht
    dsimp only
    rw [priceI, priceI, withEnds_upper P (p := trialPoint φ u t) ht.1]

theorem signed_trial_le
    (hm : ∀ φ ∈ Icc 0 π, ∀ u, |u| ≤ sin φ →
      AntitoneOn (fun t => priceI M.C_circ K (trialPoint φ u t)) (Icc (T M) (F M)))
    (hf : ClosedTrial p q) :
    priceI M.C_circ (signedPrice M.C_circ (withEnds P K)) q ≤
      priceI M.C_circ (signedPrice M.C_circ (withEnds P K)) p := by
  obtain ⟨hp, ht, hq, _⟩ := hf.2.2
  exact signed_trial_le_of_antitone
    (fun φ hφ u hu => hK.trial_antitone hφ hu (hm φ hφ u hu))
    hf ⟨hp, ht.trans_lt hq⟩ ⟨hp.trans_le ht, hq⟩

end MatchesEnds

universe v

def ContinuousMiddle (M : MatchingRootBounds) (K : PhysState → ℝ) : Prop :=
  ∀ {X : Type v} [TopologicalSpace X] {φ u t : X → ℝ},
    Continuous φ → Continuous u → Continuous t →
    (∀ x, φ x ∈ Icc 0 π) → (∀ x, |u x| ≤ sin (φ x)) → (∀ x, t x ∈ Icc (T M) (F M)) →
    Continuous (fun x => K (trialPoint (φ x) (u x) (t x)))

section

variable {X : Type v} [TopologicalSpace X] {p : X → PhysState}

theorem ContinuousMiddle.signed_continuous (hm : ContinuousMiddle.{v} M K)
    (hφ : Continuous (fun x => (p x).φ)) (ht : Continuous (fun x => (p x).t))
    (he : Continuous (fun x => (p x).e)) (hh : Continuous (fun x => (p x).h))
    (hc : ∀ x, (p x).IsClosedPriced) (htm : ∀ x, (p x).t ∈ Icc (T M) (F M)) :
    Continuous (fun x => signedPrice M.C_circ K (p x)) := by
  have pos {q : X → PhysState} (hφ' : Continuous (fun x => (q x).φ))
      (ht' : Continuous (fun x => (q x).t)) (hh' : Continuous (fun x => (q x).h))
      (hc' : ∀ x, (q x).IsClosedPriced) (hm' : ∀ x, (q x).t ∈ Icc (T M) (F M)) :
      ContinuousOn (fun x => signedPrice M.C_circ K (q x)) {x | 0 ≤ (q x).e} := by
    have hs (x : X) := middle_sin_pos (hm' x)
    have ha (x : X) := ((closedPriced_iff _).mp (hc' x)).1
    have hu : Continuous (fun x => trialU (q x)) :=
      (hh'.sub ((continuous_cos.comp hφ').mul (continuous_cos.comp ht'))).div
        (continuous_sin.comp ht') (fun x => (hs x).ne')
    have hk := hm hφ' hu ht' (fun x => (ha x).1) (fun x => abs_trialU_le (ha x) (hs x)) hm'
    apply hk.continuousOn.congr
    intro x hx
    have h := e_eq_sin_of_nonneg (hc' x) hx
    have hpos := (hs x).trans_eq h.symm
    simp only [trialPoint_eq h (hs x).ne', signedPrice, hpos.ne', hpos.not_gt, ↓reduceIte]
  let e := fun x => (p x).e
  rw [← continuousOn_univ, ← preimage_univ (f := e), ← Iic_union_Ici (a := 0), preimage_union]
  refine ContinuousOn.union_of_isClosed ?_ (pos hφ ht hh hc htm)
    (isClosed_Iic.preimage he) (isClosed_Ici.preimage he)
  have hr := pos (q := fun x => reflect (p x)) (continuous_const.sub hφ) ht hh.neg
    (fun x => reflect_closed (hc x)) htm
  have hs : e ⁻¹' Iic 0 ⊆ {x | 0 ≤ (reflect (p x)).e} :=
    fun x hx => show 0 ≤ -(p x).e from neg_nonneg.mpr hx
  exact (hr.mono hs).congr fun x _ => (signedPrice_reflect _ (p x)).symm

theorem MatchesEnds.signed_continuous {P : ProfileBounds M} (hK : MatchesEnds P K)
    (hm : ContinuousMiddle.{v} M K)
    (hφ : Continuous (fun x => (p x).φ)) (ht : Continuous (fun x => (p x).t))
    (he : Continuous (fun x => (p x).e)) (hh : Continuous (fun x => (p x).h))
    (hc : ∀ x, (p x).IsClosedPriced) :
    Continuous (fun x => signedPrice M.C_circ (withEnds P K) (p x)) := by
  let t := fun x => (p x).t
  have hmid : ContinuousOn (fun x => signedPrice M.C_circ K (p x)) (t ⁻¹' Icc (T M) (F M)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hm.signed_continuous (p := (t ⁻¹' Icc (T M) (F M)).domRestrict p)
      (hφ.comp continuous_subtypeVal) (ht.comp continuous_subtypeVal)
      (he.comp continuous_subtypeVal) (hh.comp continuous_subtypeVal)
      (fun x => hc x) (fun x => x.property)
  have cover : Iic (T M) ∪ (Icc (T M) (F M) ∪ Ici (F M)) = univ := by
    rw [Icc_union_Ici_eq_Ici (T_lt_F M).le, Iic_union_Ici]
  rw [← continuousOn_univ, ← preimage_univ (f := t), ← cover, preimage_union, preimage_union]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_Icc.preimage ht) (isClosed_Ici.preimage ht)) (isClosed_Iic.preimage ht)
    ((isClosed_Icc.preimage ht).union (isClosed_Ici.preimage ht))
  · exact (signed_KLower_continuousOn P (p := p) hφ.continuousOn ht.continuousOn
      he.continuousOn hh.continuousOn (fun x _ => hc x) (fun _ hx => hx)).congr
      fun _ hx => signed_withEnds_lower P hx
  · exact hmid.congr fun x hx => hK.signed_middle (hc x) hx
  · exact (signed_KUpper_continuousOn P (p := p) hφ.continuousOn ht.continuousOn
      he.continuousOn hh.continuousOn (fun x _ => hc x) (fun _ hx => hx)).congr
      fun _ hx => signed_withEnds_upper P hx

end

def fullK₀ : PhysState → ℝ := signedPrice M.C_circ (withEnds P (K₀ P))

theorem fullK₀_reflect (p : PhysState) : fullK₀ P (reflect p) = fullK₀ P p :=
  signedPrice_reflect _ _

theorem fullK₀_supplement : SupplementOdd (fullK₀ P) :=
  signedPrice_supplement _ (withEnds_supplement P (K₀_supplement P))

end

end DelaunayDirect.MediumAngles
