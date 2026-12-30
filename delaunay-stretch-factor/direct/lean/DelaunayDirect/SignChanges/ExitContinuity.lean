import DelaunayDirect.SignChanges.MixedSigns

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ProfileGrid

noncomputable section

variable {X : Type*} [TopologicalSpace X] {S : Set X}

theorem continuousOn_maxInterval {Y : Type*} [ConditionallyCompleteLinearOrder Y]
    [TopologicalSpace Y] [OrderTopology Y] {a b : X → ℝ} {g : X → ℝ → Y}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hab : ∀ x ∈ S, a x ≤ b x)
    (hg : ContinuousOn (fun p : X × ℝ => g p.1 p.2)
      {p | p.1 ∈ S ∧ p.2 ∈ Icc (a p.1) (b p.1)}) :
    ContinuousOn (fun x => sSup (g x '' Icc (a x) (b x))) S := by
  let J := Icc (0 : ℝ) 1
  let r (x : S) := SignChanges.coord (a x) (b x - a x)
  have onto (x : S) : r x '' J = Icc (a x) (b x) := by
    rw [← segment_eq_Icc (hab x x.property), segment_eq_image']
    simp only [smul_eq_mul, r, SignChanges.coord, J]
  have cr : Continuous (fun p : S × J => ((p.1 : X), r p.1 p.2)) := by
    have ca := ha.domRestrict.comp (continuous_fst (Y := ↥J))
    have cb := hb.domRestrict.comp (continuous_fst (Y := ↥J))
    exact (continuous_subtypeVal.comp continuous_fst).prodMk
      (ca.add ((continuous_subtypeVal.comp continuous_snd).mul (cb.sub ca)))
  have cg : Continuous (fun p : S × J => g p.1 (r p.1 p.2)) := by
    refine hg.comp_continuous cr (fun p => ⟨p.1.property, ?_⟩)
    exact (onto p.1) ▸ mem_image_of_mem (r p.1) p.2.property
  rw [continuousOn_iff_continuous_domRestrict]
  have h := isCompact_univ.continuous_sSup (f := fun x : S => g x ∘ r x ∘ (Subtype.val : J → ℝ)) cg
  convert h using 1
  ext x
  change sSup (g x '' Icc (a x) (b x)) = _
  rw [image_comp, image_comp, image_univ, Subtype.range_val, onto]

variable {M : MatchingRootBounds} (P : ProfileBounds M)
  {φ t h u : X → ℝ} {f : ℝ → ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ

theorem ProfileGrid.continuousOn_profileB : ContinuousOn (profileB P) (Icc 0 π) := by
  have lo : ContinuousOn (profileB P) (Icc 0 T) := by
    have hc : Continuous (fun x => C * cos x - 1) := by fun_prop
    apply hc.continuousOn.congr
    intro x hx
    have h₀ := profileG_zero P hx.2
    unfold profileG G_of at h₀
    change profileB P x = C * cos x - 1
    linarith only [h₀]
  have mid : ContinuousOn (profileB P) (Icc T F) :=
    HasDerivWithinAt.continuousOn fun _ => dProfileB P
  have hi : ContinuousOn (profileB P) (Icc F π) :=
    continuousOn_const.congr (profileB_upper P)
  have ht : 0 ≤ T := le_trans (by norm_num) M.hr0_bounds.1.le
  have hF := ((start_lt_root P).trans (root_bounds P).1).le
  rw [← Icc_union_Icc_eq_Icc ht (hF.trans (F_lt_pi M).le),
    ← Icc_union_Icc_eq_Icc hF (F_lt_pi M).le]
  exact lo.union_of_isClosed (mid.union_of_isClosed hi isClosed_Icc isClosed_Icc)
    isClosed_Icc (isClosed_Icc.union isClosed_Icc)

theorem continuousOn_endMinimum (cφ : ContinuousOn φ S) (ct : ContinuousOn t S)
    (ch : ContinuousOn h S) (ht : MapsTo t S (Icc 0 T)) :
    ContinuousOn (fun x => sInf (endCosts P (φ x) (t x) (h x))) S := by
  let D := {p : X × ℝ | p.1 ∈ S ∧ p.2 ∈ Icc (t p.1) (π - t p.1)}
  have fst : MapsTo Prod.fst D S := fun _ hp => hp.1
  have snd : MapsTo Prod.snd D (Icc 0 π) := fun _ hp =>
    ⟨(ht hp.1).1.trans hp.2.1, hp.2.2.trans (sub_le_self _ (ht hp.1).1)⟩
  have cb := (continuousOn_profileB P).comp' continuousOn_snd snd
  have cp := cφ.comp' continuousOn_fst fst
  have cd := ct.comp' continuousOn_fst fst
  have cH := ch.comp' continuousOn_fst fst
  refine continuousOn_maxInterval (Y := ℝᵒᵈ)
    (g := fun x y => rawK C (profileB P) (t x) y - C * h x * sin (φ x - y))
    ct (continuousOn_const.sub ct) (fun x hx => ?_) ?_
  · linarith only [(ht hx).2, M.hr0_bounds.2, pi_gt_three]
  · unfold rawK
    fun_prop

theorem endMinimum_zero {p : ℝ} (hp : p ∈ Icc 0 π) :
    IsLeast (endCosts P p 0 (cos p)) (P_pi2 - C * sin p) := by
  have eq (y : ℝ) : rawK C (profileB P) 0 y - C * cos p * sin (p - y) =
      P_pi2 - C * sin p * cos (p - y) := by
    have e := sin_sub p (p - y)
    rw [sub_sub_cancel] at e
    simp only [rawK, sub_zero, sin_zero, add_zero, mul_zero, zero_mul]
    rw [e]
    ring
  rw [endCosts, sub_zero]
  refine ⟨⟨p, hp, (eq p).trans (by rw [sub_self, cos_zero, mul_one])⟩, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  simp only [eq]
  have hc : 0 ≤ C := le_trans (by norm_num [C_lo15]) M.hC_lo.le
  exact sub_le_sub_left (mul_le_of_le_one_right
    (mul_nonneg hc (sin_nonneg_of_mem_Icc hp)) (cos_le_one _)) _

theorem middle_sin_ne {x : ℝ} (hx : x ∈ Icc T F) : sin x ≠ 0 :=
  ((lt_trans (by norm_num) M.ha0_root.1).trans_le (physical_sine hx).1).ne'

theorem continuousOn_exitOffer (hf : IsExitInverse T f) (cφ : ContinuousOn φ S)
    (cu : ContinuousOn u S) (ct : ContinuousOn t S) (ht : MapsTo t S (Icc T F)) :
    ContinuousOn (fun x => exitOffer P f (φ x) (u x) (t x)) S := by
  have cf := (HasDerivWithinAt.continuousOn hf.df).comp' ct ht
  have cψ : ContinuousOn (fun x => π - φ x - t x + f (t x)) S :=
    ((continuousOn_const.sub cφ).sub ct).add cf
  have cH : ContinuousOn (fun x => -(cos (t x) * cos (φ x) + sin (t x) * u x)) S := by fun_prop
  have cm := continuousOn_endMinimum P cψ cf cH
    (fun _ hx => Ioc_subset_Icc_self (hf.value _ (ht hx)))
  have cn : ContinuousOn (fun x => t x - P_pi2 + C * cos (t x) * sin (φ x)) S := by fun_prop
  exact (cn.add cm).div (continuous_sin.comp_continuousOn ct)
    (fun _ hx => middle_sin_ne (ht hx))

theorem continuousOn_exitMax (hf : IsExitInverse T f) (cφ : ContinuousOn φ S)
    (cu : ContinuousOn u S) (ct : ContinuousOn t S) (ht : MapsTo t S (Icc T F)) :
    ContinuousOn (fun x => sSup (exitOffer P f (φ x) (u x) '' Icc (t x) F)) S := by
  refine continuousOn_maxInterval (g := fun x => exitOffer P f (φ x) (u x))
    ct continuousOn_const (fun _ hx => (ht hx).2) ?_
  exact continuousOn_exitOffer P hf (cφ.comp' continuousOn_fst (fun _ hp => hp.1))
    (cu.comp' continuousOn_fst (fun _ hp => hp.1)) continuousOn_snd
    (fun _ hp => ⟨(ht hp.1).1.trans hp.2.1, hp.2.2⟩)

end

end DelaunayDirect.SignChanges
