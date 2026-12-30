import DelaunayDirect.MixedFaces.LowerEnd
import DelaunayDirect.MixedFaces.MiddleExit

namespace DelaunayDirect.MixedFaces

open DirectModel MediumAngles Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p q : PhysState}

theorem k_T_T : k P (T M) (T M) = 0 := by
  rw [← untiltedK_saturation P, untiltedK, G_zero P le_rfl, sub_self, sin_zero, sin_T]
  linarith only [T_add_a M]

theorem KEnd_T_le_common_tilt (α h : ℝ) :
    KEnd P (α - sin (T M)) (T M) h ≤ -(M.C_circ * h * sin (α - P_pi2)) := by
  have ht : T M ∈ Icc (T M) (π - T M) := left_mem_Icc.mpr (T_lt_F M).le
  have htest := (KEnd_isLeast P (α - sin (T M)) h (T_acute M).2.le).2 (mem_image_of_mem _ ht)
  have hθ : α - sin (T M) - T M = α - P_pi2 := by
    rw [sin_T, sub_sub, add_comm M.a0, T_add_a]
  rwa [k_T_T P, hθ, zero_sub] at htest

theorem fullK_lower_pos_le_common_tilt (hp : p.IsClosedPriced) (ep : 0 < p.e) (ht : p.t ≤ T M) :
    fullK P p ≤ -(M.C_circ * p.h * sin (p.alpha - P_pi2)) := by
  have hm := KEnd_mono P p.alpha p.h ⟨(time_mem_of_label_ne_zero hp ep.ne').1, ht⟩
    ⟨(T_acute M).1, le_rfl⟩ ht
  have hφ : p.alpha - sin p.t = p.φ := by
    rw [PhysState.alpha, ← e_eq_sin_of_nonneg hp ep.le, add_sub_cancel_right]
  dsimp only at hm
  rw [hφ] at hm
  rw [fullK_lower_pos_eq P hp ep ht]
  exact hm.trans (KEnd_T_le_common_tilt P p.alpha p.h)

theorem fullK_pos_neg_spanning (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0)
    (hp : F M ≤ p.t) (hq : q.t ≤ T M) : fullK P q ≤ fullK P p := by
  have hl := fullK_lower_pos_le_common_tilt P (supplement_closed hf.1) ep (sub_le_comm.mp hp)
  have hr := fullK_lower_pos_le_common_tilt P (reflect_closed hf.2.1) (neg_pos.mpr eq) hq
  rw [fullK_supplement, alpha_supplement, hf.2.2.2.1] at hl
  rw [fullK_reflect, alpha_reflect, show π - q.alpha - P_pi2 = -(q.alpha - P_pi2) by
    unfold P_pi2; ring, sin_neg] at hr
  dsimp only [supplement, reflect] at hl hr
  rw [hf.2.2.1] at hl
  linarith only [hl, hr]

theorem fullK_pos_neg_face_le (H : CrossingSigns M) (O : OutsideSign P) (Q : TightSign P)
    (C : CutSign P) (D : ClampsSign P) (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0) :
    fullK P q ≤ fullK P p := by
  rcases lt_or_ge p.t (T M) with hl | hl
  · exact fullK_pos_neg_lower P O Q hf ep eq hl.le
  rcases le_or_gt p.t (F M) with hm | hu
  · exact fullK_pos_neg_of_middle P H O Q C D hf ep eq (.inl ⟨hl, hm⟩)
  rcases lt_or_ge (F M) q.t with hr | hr
  · exact fullK_pos_neg_upper P O Q hf ep eq hr.le
  rcases le_or_gt (T M) q.t with hm | ht
  · exact fullK_pos_neg_of_middle P H O Q C D hf ep eq (.inr ⟨hm, hr⟩)
  exact fullK_pos_neg_spanning P hf ep eq hu.le ht.le

end

end DelaunayDirect.MixedFaces
