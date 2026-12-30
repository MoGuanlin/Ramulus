import DelaunayDirect.MixedFaces.Geometry
import DelaunayDirect.MediumAngles

namespace DelaunayDirect.MixedFaces

open DirectModel MediumAngles Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p q : PhysState}

theorem exitState_neg (ht : p.t ∈ Icc (T M) (F M)) : (exitState M p).e < 0 :=
  neg_lt_zero.mpr (sin_exitAngle_pos ht)

theorem fullK_exitState_eq_exitK (hr : (exitState M p).IsClosedPriced)
    (ht : p.t ∈ Icc (T M) (F M)) : fullK P (exitState M p) = exitK P p.t p := by
  have hf : (exitState M p).t ∈ Ioc 0 (T M) := exitAngle_mem ht
  have hs := (middle_sin_pos ht).ne'
  have hh : trialHeight p.φ (trialU p) p.t = p.h := height_trialU hs
  rw [fullK, signed_withEnds_lower P hf.2,
    signed_KLower_nonpos P hr hf.2 (exitState_neg ht).le,
    KLower_pos P (p := reflect (exitState M p)) hf.1, reflect_exitState,
    exitK, priceK, exitL, mul_div_cancel₀ _ hs, exitMinimum_eq_KEnd, hh]
  dsimp only
  ring

theorem fullK_le_exitState (hf : ClosedFace (exitState M p) q) (eq : q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M)) : fullK P q ≤ fullK P (exitState M p) := by
  have hr : (exitState M p).t ≤ T M := (exitAngle_mem ht).2
  unfold fullK
  rw [signed_withEnds_lower P hr, signed_withEnds_lower P (hf.t_le.trans hr)]
  exact signed_KLower_face_le P hf hr (mul_nonneg_of_nonpos_of_nonpos (exitState_neg ht).le eq.le)

variable (H : CrossingSigns M) (O : OutsideSign P) (Q : TightSign P) (C : CutSign P)
  (D : ClampsSign P)
include H O Q C D

theorem fullK_exitState_le (hf : ClosedFace p (exitState M p)) (ep : 0 < p.e)
    (ht : p.t ∈ Icc (T M) (F M)) : fullK P (exitState M p) ≤ fullK P p := by
  rw [fullK_exitState_eq_exitK P hf.2.1 ht, H.fullK_middle P O Q C hf.1 ht,
    signedPrice, ite_eq_right ep.ne', ite_eq_right ep.not_gt]
  exact exitK_le_correctedK P D ((closedPriced_iff p).mp hf.1).1.1 ht ⟨le_rfl, ht.2⟩

theorem fullK_pos_neg_of_input_middle (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M)) : fullK P q ≤ fullK P p := by
  obtain ⟨h₁, h₂⟩ := exitState_faces hf ep eq ht
  exact (fullK_le_exitState P h₂ eq ht).trans (fullK_exitState_le P H O Q C D h₁ ep ht)

theorem fullK_pos_neg_of_middle (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M) ∨ q.t ∈ Icc (T M) (F M)) : fullK P q ≤ fullK P p := by
  rcases ht with hp | hq
  · exact fullK_pos_neg_of_input_middle P H O Q C D hf ep eq hp
  have h := fullK_pos_neg_of_input_middle P H O Q C D (reflect_face (supplement_face hf))
    (neg_pos.mpr eq) (neg_neg_of_pos ep) (supplement_mem_middle hq)
  rwa [fullK_reflect, fullK_reflect, fullK_supplement, fullK_supplement, neg_le_neg_iff] at h

theorem fullK_mixed_face_le_of_middle (hf : ClosedFace p q) (he : p.e * q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M) ∨ q.t ∈ Icc (T M) (F M)) : fullK P q ≤ fullK P p := by
  rcases mul_neg_iff.mp he with ⟨ep, eq⟩ | ⟨ep, eq⟩
  · exact fullK_pos_neg_of_middle P H O Q C D hf ep eq ht
  have h := fullK_pos_neg_of_middle P H O Q C D (reflect_face hf)
    (neg_pos.mpr ep) (neg_neg_of_pos eq) ht
  rwa [fullK_reflect, fullK_reflect] at h

end

end DelaunayDirect.MixedFaces
