import DelaunayDirect.MixedFaces.Geometry
import DelaunayDirect.MixedFaces.Saturation
import DelaunayDirect.MediumAngles.CorrectedTrial

namespace DelaunayDirect.MixedFaces

open DirectModel MediumAngles Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p q : PhysState} {x s t θ : ℝ}

theorem time_mem_of_label_ne_zero (hp : p.IsClosedPriced) (he : p.e ≠ 0) :
    p.t ∈ Ioo 0 π := by
  have ht := ((closedPriced_iff p).mp hp).1.2.1
  obtain ⟨h₀, hπ⟩ := not_or.mp ((closedPriced_e_zero_iff hp).not.mp he)
  exact ⟨ht.1.lt_of_ne (Ne.symm h₀), ht.2.lt_of_ne hπ⟩

theorem tiltInterval_subset_of_face (hf : ClosedFace p q) :
    tiltInterval p.φ p.t ⊆ tiltInterval q.φ q.t := by
  obtain ⟨hl, hu⟩ := abs_le.mp hf.2.2.2.2
  exact Icc_subset_Icc (min_le_min le_rfl (by linarith only [hu]))
    (max_le_max le_rfl (by linarith only [hl]))

theorem neg_mem_tiltInterval (hθ : θ ∈ tiltInterval x t) :
    -θ ∈ tiltInterval (π - x) t := by
  rw [tiltInterval, mem_Icc, min_le_iff, le_max_iff] at hθ ⊢
  exact ⟨hθ.2.imp neg_nonneg.mpr (fun h => by linarith only [h]),
    hθ.1.imp neg_nonpos.mpr (fun h => by linarith only [h])⟩

theorem fullK_lower_pos_eq (hp : p.IsClosedPriced) (ep : 0 < p.e) (ht : p.t ≤ T M) :
    fullK P p = KEnd P p.φ p.t p.h := by
  rw [fullK, signed_withEnds_lower P ht, signed_KLower_nonneg P hp ht ep.le,
    KLower_pos P (time_mem_of_label_ne_zero hp ep.ne').1]

theorem fullK_lower_pos_le_tilt (hp : p.IsClosedPriced) (ep : 0 < p.e) (ht : p.t ≤ T M)
    (hθ : θ ∈ tiltInterval p.φ p.t) :
    fullK P p ≤ endTiltCost M (G P) p.φ p.t p.h θ := by
  rw [fullK_lower_pos_eq P hp ep ht]
  exact (KEnd_isLeast_tilt P ((closedPriced_iff p).mp hp).1
    ⟨(time_mem_of_label_ne_zero hp ep.ne').1, ht⟩ (w := G P) (fun _ _ => rfl)).2
    (mem_image_of_mem _ hθ)

theorem fullK_lower_pos_attained (hp : p.IsClosedPriced) (ep : 0 < p.e) (ht : p.t ≤ T M) :
    ∃ θ ∈ tiltInterval p.φ p.t, p.φ - θ ∈ Icc p.t (π - p.t) ∧
      endTiltCost M (G P) p.φ p.t p.h θ = fullK P p := by
  obtain ⟨r, hr, he⟩ := (KEnd_isLeast P p.φ p.h (ht.trans (T_acute M).2.le)).1
  have hθ : p.φ - r ∈ tiltInterval p.φ p.t :=
    ⟨(min_le_right ..).trans (by linarith only [hr.2]),
      (sub_le_sub_left hr.1 p.φ).trans (le_max_right ..)⟩
  refine ⟨p.φ - r, hθ, by rwa [sub_sub_cancel], ?_⟩
  rw [endTiltCost, sub_sub_cancel, untiltedK_saturation, fullK_lower_pos_eq P hp ep ht]
  exact he

variable (O : OutsideSign P) (Q : TightSign P)
include O Q

theorem k_tight_return_le (hx : x ∈ Icc 0 π) (hs : s ∈ Ioc 0 saturationCap) :
    k P (π - x - s + saturationAngle s) (saturationAngle s) ≤ k P x s := by
  have hs' := Ioc_subset_Icc_self hs
  have hsin := sin_pos_of_pos_of_lt_pi hs.1
    (strip_lt_pi (Icc_subset_Icc_right saturationCap_le_stripCap hs'))
  have hg := mul_le_mul_of_nonneg_left (saturationTrial_le_all P O Q hx hs') hsin.le
  rw [saturationTrial, ← mul_assoc, mul_div_cancel₀ _ hsin.ne'] at hg
  have hsin' : sin (π - x - s) = sin (x + s) := by rw [sub_sub, sin_pi_sub]
  rw [← untiltedK_saturation P, untiltedK, k, add_sub_cancel_right, hsin']
  linarith only [hg, (saturationAngle_spec hs').2]

theorem k_mixed_lower_le (hs : s ∈ Ioc 0 (T M)) (ht : t ∈ Ioc 0 (T M))
    (hg : t + sin t ≤ s - sin s) (hx : x ∈ Icc s (π - s)) :
    k P (π - x - sin s - sin t) t ≤ k P x s := by
  have hb : s ∈ Ioc 0 saturationCap := ⟨hs.1, hs.2.trans (saturationCap_mem M).1.le⟩
  obtain ⟨hd, he⟩ := saturationAngle_spec (Ioc_subset_Icc_self hb)
  have hdT := Icc_subset_Icc_right hs.2 hd
  have htd := ((exitParam_strictMono M).le_iff_le (Ioc_subset_Icc_self ht) hdT).mp
    (hg.trans_eq he.symm)
  have hy : π - x - sin s - sin (saturationAngle s) = π - x - s + saturationAngle s := by
    linarith only [he]
  have hr : π - x - sin s - sin (saturationAngle s) ∈
      Icc (saturationAngle s) (π - saturationAngle s) := by
    rw [hy]
    constructor <;> linarith only [hx.1, hx.2, hd.2]
  have hm := k_fixedX_mono_end P (x := π - x - sin s) ht ⟨ht.1.trans_le htd, hdT.2⟩ hr
  refine (hm (left_mem_Icc.mpr htd) (right_mem_Icc.mpr htd) htd).trans ?_
  dsimp only
  rw [hy]
  exact k_tight_return_le P O Q (Icc_subset_Icc hs.1.le (sub_le_self π hs.1.le) hx) hb

theorem fullK_pos_neg_lower (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0)
    (ht : p.t ≤ T M) : fullK P q ≤ fullK P p := by
  obtain ⟨θ, hθ, hx, he⟩ := fullK_lower_pos_attained P hf.1 ep ht
  have hq := hf.t_le.trans ht
  have htest := fullK_lower_pos_le_tilt P (reflect_closed hf.2.1) (neg_pos.mpr eq) hq
    (neg_mem_tiltInterval (tiltInterval_subset_of_face hf hθ))
  have ha := hf.2.2.2.1
  rw [PhysState.alpha, PhysState.alpha, e_eq_sin_of_nonneg hf.1 ep.le,
    e_eq_neg_sin_of_nonpos hf.2.1 eq.le] at ha
  have hy : π - q.φ - -θ = π - (p.φ - θ) - sin p.t - sin q.t := by linarith only [ha]
  rw [fullK_reflect] at htest
  refine htest.trans (le_trans ?_ he.le)
  simp only [endTiltCost, untiltedK_saturation, reflect, hy, sin_neg, mul_neg, neg_mul,
    neg_neg, hf.2.2.1]
  exact sub_le_sub_right (k_mixed_lower_le P O Q ⟨(time_mem_of_label_ne_zero hf.1 ep.ne').1, ht⟩
    ⟨(time_mem_of_label_ne_zero hf.2.1 eq.ne).1, hq⟩
    (mixed_face_guard hf (mul_neg_of_pos_of_neg ep eq)) hx) _

theorem fullK_pos_neg_upper (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0)
    (ht : F M ≤ q.t) : fullK P q ≤ fullK P p := by
  have h := fullK_pos_neg_lower P O Q (reflect_face (supplement_face hf))
    (neg_pos.mpr eq) (neg_neg_of_pos ep) (sub_le_comm.mp ht)
  rwa [fullK_reflect, fullK_reflect, fullK_supplement, fullK_supplement, neg_le_neg_iff] at h

end

end DelaunayDirect.MixedFaces
