import DelaunayDirect.MediumAngles.ExitMedian
import DelaunayDirect.MediumAngles.ExitOrder

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p : PhysState}
  {α h x y t A : ℝ}

theorem positivePath_trialU_strict (hx : x ∈ faceTimes α h) (hy : y ∈ faceTimes α h)
    (ht : t ∈ Ioo x y) :
    α - sin t ∈ Ioo 0 π ∧ |trialU (facePoint α h t)| < sin (α - sin t) := by
  obtain ⟨hφ, ht', hl, hu⟩ := positivePath_strict (α := α) hx hy ht
  have hs := sin_pos_of_pos_of_lt_pi ht'.1 ht'.2
  refine ⟨hφ, ?_⟩
  rw [cos_add] at hl
  rw [cos_sub] at hu
  rw [trialU, facePoint, abs_lt, lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor <;> linarith only [hl, hu]

theorem K₀_lt_correctedK_iff (D : ClampsSign P) (hφ : p.φ ∈ Icc 0 π)
    (ht : p.t ∈ Icc (T M) (F M)) :
    K₀ P p < correctedK P p ↔ I₀ P p < lowerExit P p.φ (trialU p) p.t := by
  have ho := lowerExit_le_upperExit P D hφ (trialU p) ht
  rw [← sub_pos, correctedK_sub_K₀ P ht, mul_pos_iff_of_pos_left (middle_sin_pos ht),
    sub_pos, correctedI_eq_median, median, min_eq_left ho, lt_max_iff]
  exact or_iff_left (not_lt_of_ge (min_le_left _ _))

theorem correctedI_eq_lowerExit_of_gt (D : ClampsSign P) (hφ : p.φ ∈ Icc 0 π)
    (ht : p.t ∈ Icc (T M) (F M)) (hg : K₀ P p < correctedK P p) :
    correctedI P p = lowerExit P p.φ (trialU p) p.t := by
  rw [correctedI_eq_median, median_eq_left ((K₀_lt_correctedK_iff P D hφ ht).mp hg).le
    (lowerExit_le_upperExit P D hφ _ ht)]

def exitK (A : ℝ) : PhysState → ℝ :=
  priceK M.C_circ (fun p => exitL P p.φ (trialU p) A)

theorem exitK_le_correctedK (D : ClampsSign P) (hφ : p.φ ∈ Icc 0 π)
    (ht : p.t ∈ Icc (T M) (F M)) (hA : A ∈ Icc p.t (F M)) :
    exitK P A p ≤ correctedK P p := by
  have ho := lowerExit_le_upperExit P D hφ (trialU p) ht
  have hl := (lowerExit_isGreatest P p.φ (trialU p) ht).2 (mem_image_of_mem _ hA)
  rw [exitK, correctedK, priceK, priceK, correctedI_eq_median, median, min_eq_left ho]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hl.trans (le_max_left _ _))
    (middle_sin_pos ht).le) _

theorem exitK_eq_correctedK_of_max (D : ClampsSign P) (hφ : p.φ ∈ Icc 0 π)
    (ht : p.t ∈ Icc (T M) (F M)) (hg : K₀ P p < correctedK P p)
    (he : exitL P p.φ (trialU p) A = lowerExit P p.φ (trialU p) p.t) :
    exitK P A p = correctedK P p := by
  rw [exitK, correctedK, priceK, priceK, correctedI_eq_lowerExit_of_gt P D hφ ht hg, he]

def immediateExitK (α h t : ℝ) : ℝ := exitK P t (facePoint α h t)

theorem exitOrientation_immediate (α : ℝ) (ht : t ∈ Icc (T M) (F M)) :
    exitOrientation M (α - sin t) t = π - α - sin (exitAngle M t) := by
  unfold exitOrientation
  linarith only [exitAngle_eq ht]

theorem immediateExitK_eq (α h : ℝ) (ht : t ∈ Icc (T M) (F M)) :
    let f := exitAngle M t
    immediateExitK P α h t =
      sInf ((fun y => k P y f + M.C_circ * h * sin (π - α - sin f - y)) '' Icc f (π - f)) := by
  have hs := (middle_sin_pos ht).ne'
  have hh : trialHeight (α - sin t) (trialU (facePoint α h t)) t = h :=
    height_trialU (p := facePoint α h t) hs
  have he : immediateExitK P α h t = exitMinimum P (α - sin t) (trialU (facePoint α h t)) t := by
    unfold immediateExitK exitK priceK exitL
    dsimp only [facePoint]
    rw [mul_div_cancel₀ _ hs]
    ring
  rw [he, exitMinimum, exitInterval]
  unfold exitCost
  rw [hh, exitOrientation_immediate α ht]

theorem immediateExitK_mono (α h : ℝ) :
    MonotoneOn (immediateExitK P α h) (Icc (T M) (F M)) := by
  intro t ht w hw htw
  rw [immediateExitK_eq P α h ht, immediateExitK_eq P α h hw]
  exact exitMinimum_mono P (π - α) h (exitAngle_mem ht) (exitAngle_mem hw)
    ((exitAngle_strictMono M).monotoneOn ht hw htw)

theorem exitK_le_correctedK_right (D : ClampsSign P) (h : ℝ)
    (hφ : α - sin t ∈ Ioo 0 π) (ht : T M ≤ t) :
    ∀ᶠ w in 𝓝[>] t, ∀ A ∈ Icc w (F M),
      exitK P A (facePoint α h w) ≤ correctedK P (facePoint α h w) := by
  have hc : ContinuousAt (fun w => α - sin w) t := continuousAt_const.sub continuous_sin.continuousAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hc.preimage_mem_nhds (Icc_mem_nhds hφ.1 hφ.2))] with w hw hwφ
  intro A hA
  exact exitK_le_correctedK P D (p := facePoint α h w) hwφ
    ⟨ht.trans (le_of_lt hw), hA.1.trans hA.2⟩ hA

theorem immediateExitK_liminf_nonneg (D : ClampsSign P) (hφ : α - sin t ∈ Ioo 0 π)
    (ht : t ∈ Ico (T M) (F M)) (he : immediateExitK P α h t = correctedK P (facePoint α h t)) :
    0 ≤ liminf (fun w => (slope (fun v => correctedK P (facePoint α h v)) t w : EReal))
      (𝓝[>] t) := by
  refine (le_liminf_of_le) ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2, exitK_le_correctedK_right P D h hφ ht.1] with w hw hl
  have hm := immediateExitK_mono P α h (Ico_subset_Icc_self ht)
    ⟨ht.1.trans hw.1.le, hw.2.le⟩ hw.1.le
  rw [EReal.coe_nonneg, slope_def_field, ← he]
  exact div_nonneg (sub_nonneg.mpr (hm.trans (hl w (left_mem_Icc.mpr hw.2.le))))
    (sub_nonneg.mpr hw.1.le)

theorem fixedExitK_support (D : ClampsSign P) (h : ℝ) (hφ : α - sin t ∈ Ioo 0 π)
    (ht : T M ≤ t) (hA : A ∈ Ioc t (F M)) :
    ∀ᶠ w in 𝓝[>] t, exitK P A (facePoint α h w) ≤ correctedK P (facePoint α h w) := by
  filter_upwards [Ioo_mem_nhdsGT hA.1, exitK_le_correctedK_right P D h hφ ht] with w hw hl
  exact hl A ⟨hw.2.le, hA.2⟩

theorem fixedExitK_le_liminf (D : ClampsSign P) (hφ : α - sin t ∈ Ioo 0 π)
    (ht : T M ≤ t) (hA : A ∈ Ioc t (F M))
    (he : exitK P A (facePoint α h t) = correctedK P (facePoint α h t)) {m : ℝ}
    (hd : HasDerivWithinAt (fun w => exitK P A (facePoint α h w)) m (Ioi t) t) :
    (m : EReal) ≤ liminf (fun w => (slope (fun v => correctedK P (facePoint α h v)) t w : EReal))
      (𝓝[>] t) := by
  have hs := EReal.tendsto_coe.mpr ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd)
  refine hs.liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [self_mem_nhdsWithin, fixedExitK_support P D h hφ ht hA] with w hw hl
  rw [EReal.coe_le_coe_iff, slope_def_field, slope_def_field, he]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hl _) (sub_nonneg.mpr (le_of_lt hw))

structure LaterExit (φ u t A : ℝ) : Prop where
  time : t ∈ Ioo (T M) (F M)
  orientation : φ ∈ Ioo 0 π
  height : |u| < sin φ
  later : A ∈ Ioo t (F M)
  wins : exitL P φ u A = lowerExit P φ u t
  active : I₀ P (trialPoint φ u t) < exitL P φ u A

namespace LaterExit

variable {P} {φ u : ℝ}

theorem mem_middle (hw : LaterExit P φ u t A) : A ∈ Ioo (T M) (F M) :=
  ⟨hw.time.1.trans hw.later.1, hw.later.2⟩

theorem isLocalMax (hw : LaterExit P φ u t A) : IsLocalMax (exitL P φ u) A := by
  have hm : IsMaxOn (exitL P φ u) (Icc t (F M)) A := by
    intro B hB
    exact ((lowerExit_isGreatest P φ u (Ioo_subset_Icc_self hw.time)).2
      (mem_image_of_mem _ hB)).trans_eq hw.wins.symm
  exact hm.isLocalMax (Icc_mem_nhds hw.later.1 hw.later.2)

end LaterExit

theorem strict_exit_max_cases (D : ClampsSign P) (hp : p.e = sin p.t)
    (ht : p.t ∈ Ioo (T M) (F M)) (hφ : p.φ ∈ Ioo 0 π) (hu : |trialU p| < sin p.φ)
    (hg : K₀ P p < correctedK P p)
    (hF : exitL P p.φ (trialU p) (F M) ≤ I₀ P (trialPoint p.φ (trialU p) p.t))
    (hA : A ∈ Icc p.t (F M)) (he : exitL P p.φ (trialU p) A = lowerExit P p.φ (trialU p) p.t) :
    exitK P A p = correctedK P p ∧ A < F M ∧
      (A = p.t ∨ LaterExit P p.φ (trialU p) p.t A) := by
  have hm := Ioo_subset_Icc_self ht
  have hc := Ioo_subset_Icc_self hφ
  have ha : I₀ P (trialPoint p.φ (trialU p) p.t) < exitL P p.φ (trialU p) A := by
    rw [trialPoint_eq hp (middle_sin_pos hm).ne', he]
    exact (K₀_lt_correctedK_iff P D hc hm).mp hg
  have hlt := hA.2.lt_of_ne fun e => (hF.trans_lt ha).ne (congrArg (exitL P p.φ (trialU p)) e.symm)
  refine ⟨exitK_eq_correctedK_of_max P D hc hm hg he, hlt, ?_⟩
  exact hA.1.eq_or_lt.imp Eq.symm fun h => ⟨ht, hφ, hu, ⟨h, hlt⟩, he, ha⟩

end

end DelaunayDirect.MediumAngles
