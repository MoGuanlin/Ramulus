import DelaunayDirect.MediumAngles.Parametrization

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M)

def KEnd (φ t h : ℝ) : ℝ :=
  sInf ((fun r => k P r t - M.C_circ * h * sin (φ - r)) '' Icc t (π - t))

def kFrozen (x : ℝ) : ℝ :=
  let r := Function.invFunOn (frozenX M) (Icc (T M) (F M)) x
  k P r (d M r)

def kt (t x : ℝ) : ℝ :=
  if t < b M ∧ x ≤ transition M t then k P (x - sin t) t else kFrozen P x

def middleCost (t α h r : ℝ) : ℝ :=
  k P r (dStar M t r) - M.C_circ * h * sin (α - clippedX M t r)

def W (t α h : ℝ) : ℝ :=
  sInf (middleCost P t α h '' Icc (T M) (F M))

def WState (p : PhysState) : ℝ := W P p.t p.alpha p.h

theorem R_mem : P.R_zero ∈ Ioo (T M) (F M) := by
  obtain ⟨hl, hu⟩ := P.hR_bounds
  constructor <;> linarith [(T_bounds M).1, (T_bounds M).2, F_sub_T M, M.ha0_root.1]

theorem B_profile {r : ℝ} (hr : r ∈ Icc (T M) P.R_zero) : B P r = P.V_ext r := by
  simp [B, not_lt.mpr hr.1, hr.2]

theorem B_tail {r : ℝ} (hr : r ∈ Icc P.R_zero (F M)) :
    B P r = P.V_ext P.R_zero * (1 - (r - P.R_zero)^2 / (F M - P.R_zero)^2) := by
  obtain ⟨hl, hu⟩ := R_mem P
  rcases hr.1.eq_or_lt with rfl | h
  · simp [B_profile P (right_mem_Icc.mpr hl.le)]
  rcases hr.2.eq_or_lt with rfl | h'
  · simp [B, (hl.trans hu).not_gt, hu.not_ge, (sub_pos.mpr hu).ne']
  simp [B, (hl.trans h).not_gt, h.not_ge, h']

theorem B_continuous_mid : ContinuousOn (B P) (Icc (T M) (F M)) := by
  obtain ⟨hl, hu⟩ := R_mem P
  have hv : ContinuousOn P.V_ext (domExt M.a0) :=
    fun r hr => (P.hV_ext_reg.2 r hr).2.continuousWithinAt
  have hsub : Icc (T M) P.R_zero ⊆ domExt M.a0 :=
    Icc_subset_Icc le_rfl (by linarith [P.hR_bounds.2])
  have hq : Continuous (fun r => P.V_ext P.R_zero *
      (1 - (r - P.R_zero)^2 / (F M - P.R_zero)^2)) := by fun_prop
  rw [← Icc_union_Icc_eq_Icc hl.le hu.le]
  exact ((hv.mono hsub).congr (fun _ => B_profile P)).union_of_isClosed
    (hq.continuousOn.congr (fun _ => B_tail P)) isClosed_Icc isClosed_Icc

namespace CrossingSigns

variable (H : CrossingSigns M) {r t : ℝ}
include H

theorem kFrozen_eq (hr : r ∈ Icc (T M) (F M)) :
    kFrozen P (frozenX M r) = k P r (d M r) := by
  simp only [kFrozen, H.frozenX_strictMono.injOn.leftInvOn_invFunOn hr]

theorem kFrozen_transition (ht : t ∈ Icc (T M) (b M)) :
    kFrozen P (transition M t) = k P (crossing M t) t := by
  simpa only [frozenX, transition, H.d_crossing ht] using H.kFrozen_eq P (H.crossing_mem ht)

theorem kt_clippedX (ht : T M ≤ t) (hr : r ∈ Icc (T M) (F M)) :
    kt P t (clippedX M t r) = k P r (dStar M t r) := by
  have hf (hd : dStar M t r = d M r) :
      kFrozen P (clippedX M t r) = k P r (dStar M t r) := by
    rw [clippedX, hd]
    exact H.kFrozen_eq P hr
  unfold kt
  by_cases hb : t < b M
  · have ht' : t ∈ Icc (T M) (b M) := ⟨ht, hb.le⟩
    have he : clippedX M t (crossing M t) = transition M t := by
      rw [clippedX, H.dStar_frozen ht' le_rfl, H.d_crossing ht', transition]
    simp only [← he, (H.clippedX_strictMono ht).le_iff_le hr (H.crossing_mem ht'), hb, true_and]
    split_ifs with h
    · rw [clippedX, H.dStar_raw ht' ⟨hr.1, h⟩, add_sub_cancel_right]
    · exact hf (H.dStar_frozen ht' (le_of_not_ge h))
  simp only [hb, false_and, ↓reduceIte]
  exact hf (H.dStar_central (le_of_not_gt hb) hr)

theorem middleCost_image (ht : T M ≤ t) (α h : ℝ) :
    middleCost P t α h '' Icc (T M) (F M) =
      (fun x => kt P t x - M.C_circ * h * sin (α - x)) ''
        Icc (T M + sin (min t (b M))) (F M + M.a0) := by
  rw [← H.clippedX_image ht, image_image]
  exact image_congr fun r hr => by rw [middleCost, H.kt_clippedX P ht hr]

theorem W_eq_x (ht : T M ≤ t) (α h : ℝ) :
    W P t α h = sInf ((fun x => kt P t x - M.C_circ * h * sin (α - x)) ''
      Icc (T M + sin (min t (b M))) (F M + M.a0)) :=
  congrArg sInf (H.middleCost_image P ht α h)

theorem W_T (φ h : ℝ) : W P (T M) (φ + M.a0) h = KEnd P φ (T M) h := by
  apply congrArg sInf
  apply image_congr
  intro r hr
  have hd : dStar M (T M) r = T M := min_eq_left (H.d_mem hr).1
  rw [middleCost, clippedX, hd, sin_T, add_sub_add_right_eq_sub]

theorem W_central (ht : b M ≤ t) (α h : ℝ) : W P t α h = W P (b M) α h := by
  apply congrArg sInf
  apply image_congr
  intro r hr
  rw [middleCost, middleCost, clippedX, clippedX, H.dStar_central ht hr, H.dStar_central le_rfl hr]

variable {X : Type*} [TopologicalSpace X]

theorem middleCost_continuous {t α h r : X → ℝ} (ht : Continuous t) (ha : Continuous α)
    (hh : Continuous h) (hr : Continuous r) (hm : ∀ x, r x ∈ Icc (T M) (F M)) :
    Continuous (fun x => middleCost P (t x) (α x) (h x) (r x)) := by
  have hd : Continuous (fun x => dStar M (t x) (r x)) :=
    ht.inf (H.d_continuous.comp_continuous hr hm)
  have hB : Continuous (fun x => B P (r x)) := (B_continuous_mid P).comp_continuous hr hm
  unfold middleCost k clippedX
  fun_prop

theorem W_attained (t α h : ℝ) :
    ∃ r ∈ Icc (T M) (F M), W P t α h = middleCost P t α h r ∧
      ∀ y ∈ Icc (T M) (F M), middleCost P t α h r ≤ middleCost P t α h y := by
  refine isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr (T_lt_F M).le) ?_
  rw [continuousOn_iff_continuous_domRestrict]
  exact H.middleCost_continuous P continuous_const continuous_const continuous_const
    continuous_subtypeVal (fun x => x.property)

theorem W_isLeast_x (ht : T M ≤ t) (α h : ℝ) :
    IsLeast ((fun x => kt P t x - M.C_circ * h * sin (α - x)) ''
      Icc (T M + sin (min t (b M))) (F M + M.a0)) (W P t α h) := by
  rw [← H.middleCost_image P ht]
  obtain ⟨r, hr, he, hm⟩ := H.W_attained P t α h
  refine ⟨⟨r, hr, he.symm⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact he.trans_le (hm y hy)

theorem W_continuous {t α h : X → ℝ} (ht : Continuous t) (ha : Continuous α)
    (hh : Continuous h) : Continuous (fun x => W P (t x) (α x) (h x)) := by
  let S := Icc (T M) (F M)
  let f (x : X) := S.domRestrict (middleCost P (t x) (α x) (h x))
  have hc : Continuous ↿f :=
    H.middleCost_continuous P (ht.comp continuous_fst) (ha.comp continuous_fst)
      (hh.comp continuous_fst) (continuous_subtypeVal.comp continuous_snd) (fun x => x.2.property)
  simpa only [f, image_univ, range_domRestrict, S, W] using
    (isCompact_univ.continuous_sInf (f := f) hc)

end CrossingSigns

end

end DelaunayDirect.MediumAngles
