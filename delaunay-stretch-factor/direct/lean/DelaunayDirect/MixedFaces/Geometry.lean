import DelaunayDirect.MediumAngles.ExitExtrema

namespace DelaunayDirect.MixedFaces

open DirectModel MediumAngles Real Set

noncomputable section

variable {M : MatchingRootBounds} {p q : PhysState}

theorem e_eq_neg_sin_of_nonpos (hp : p.IsClosedPriced) (he : p.e ≤ 0) : p.e = -sin p.t :=
  neg_eq_iff_eq_neg.mp (e_eq_sin_of_nonneg (reflect_closed hp) (neg_nonneg.mpr he))

theorem mixed_abs_sub (hp : p.IsClosedPriced) (hq : q.IsClosedPriced)
    (ha : p.alpha = q.alpha) (he : p.e * q.e < 0) :
    |q.φ - p.φ| = sin p.t + sin q.t := by
  have hd : q.φ - p.φ = p.e + -q.e := by
    unfold PhysState.alpha at ha
    linarith only [ha]
  rw [hd, ← ((closedPriced_iff p).mp hp).2, ← ((closedPriced_iff q).mp hq).2,
    ← abs_neg q.e, abs_add_eq_add_abs_iff]
  rcases mul_neg_iff.mp he with ⟨ep, eq⟩ | ⟨ep, eq⟩
  · exact .inl ⟨ep.le, neg_nonneg.mpr eq.le⟩
  exact .inr ⟨ep.le, neg_nonpos.mpr eq.le⟩

theorem mixed_guard_iff (hp : p.IsClosedPriced) (hq : q.IsClosedPriced)
    (ha : p.alpha = q.alpha) (he : p.e * q.e < 0) :
    |q.φ - p.φ| ≤ p.t - q.t ↔ q.t + sin q.t ≤ p.t - sin p.t := by
  rw [mixed_abs_sub hp hq ha he]
  constructor <;> intro h <;> linarith only [h]

theorem mixed_face_guard (hf : ClosedFace p q) (he : p.e * q.e < 0) :
    q.t + sin q.t ≤ p.t - sin p.t :=
  (mixed_guard_iff hf.1 hf.2.1 hf.2.2.2.1 he).mp hf.2.2.2.2

theorem mixed_guard_of_step (hp : p.IsPriced) (hq : q.IsPriced) (hf : IsFaceStep p q)
    (ha : q.alpha = p.alpha) (he : p.e * q.e < 0) :
    q.t + sin q.t ≤ p.t - sin p.t :=
  mixed_face_guard (closedFace_of_step hp hq hf ha) he

theorem add_sin_strictMono_pi : StrictMonoOn (fun x => x + sin x) (Icc 0 π) := by
  intro x hx y hy hxy
  have hg := (abs_lt.mp (positivePath_guard 0 hx.1 hy.2 hxy)).2
  dsimp only
  linarith only [hg]

private theorem exitAngle_mem_pi {A : ℝ} (hA : A ∈ Icc (T M) (F M)) :
    exitAngle M A ∈ Icc 0 π :=
  ⟨(exitAngle_mem hA).1.le, (exitAngle_mem hA).2.trans ((T_lt_F M).le.trans (F_mem M).2)⟩

theorem mixed_le_exitAngle (hf : ClosedFace p q) (he : p.e * q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M)) : q.t ≤ exitAngle M p.t := by
  have hq := ((closedPriced_iff q).mp hf.2.1).1.2.1
  exact (add_sin_strictMono_pi.le_iff_le hq (exitAngle_mem_pi ht)).mp
    ((mixed_face_guard hf he).trans_eq (exitAngle_eq ht).symm)

theorem mixed_tight_iff (hf : ClosedFace p q) (he : p.e * q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M)) :
    |q.φ - p.φ| = p.t - q.t ↔ q.t = exitAngle M p.t := by
  have hq := ((closedPriced_iff q).mp hf.2.1).1.2.1
  rw [mixed_abs_sub hf.1 hf.2.1 hf.2.2.2.1 he,
    ← add_sin_strictMono_pi.eq_iff_eq hq (exitAngle_mem_pi ht), exitAngle_eq ht]
  constructor <;> intro h <;> linarith only [h]

theorem mixed_middle_contact (hf : ClosedFace p q) (he : p.e * q.e < 0)
    (hp : p.t ∈ Icc (T M) (F M)) (hq : q.t ∈ Icc (T M) (F M)) :
    p.t = F M ∧ q.t = T M ∧ |q.φ - p.φ| = p.t - q.t := by
  have hle := mixed_le_exitAngle hf he hp
  have hT := (exitAngle_mem hp).2
  have hqT := le_antisymm (hle.trans hT) hq.1
  have heq := le_antisymm hle (hT.trans hq.1)
  have hpF := (exitAngle_strictMono M).injOn hp (right_mem_Icc.mpr (T_lt_F M).le)
    (heq.symm.trans (hqT.trans (exitAngle_F M).symm))
  exact ⟨hpF, hqT, (mixed_tight_iff hf he hp).mpr heq⟩

def exitState (M : MatchingRootBounds) (p : PhysState) : PhysState :=
  ⟨p.φ + exitShift M p.t, exitAngle M p.t, -sin (exitAngle M p.t), p.h⟩

theorem reflect_exitState (M : MatchingRootBounds) (p : PhysState) :
    reflect (exitState M p) =
      ⟨exitOrientation M p.φ p.t, exitAngle M p.t, sin (exitAngle M p.t), -p.h⟩ := by
  simp only [reflect, exitState, exitShift, exitOrientation, neg_neg, PhysState.mk.injEq,
    and_true]
  ring

theorem exitState_alpha (hp : p.IsClosedPriced) (ep : 0 < p.e)
    (ht : p.t ∈ Icc (T M) (F M)) : (exitState M p).alpha = p.alpha := by
  rw [PhysState.alpha, PhysState.alpha, e_eq_sin_of_nonneg hp ep.le]
  dsimp only [exitState]
  rw [exitShift_eq ht]
  ring

theorem exitState_tight (ht : p.t ∈ Icc (T M) (F M)) :
    |(exitState M p).φ - p.φ| = p.t - (exitState M p).t := by
  dsimp only [exitState, exitShift]
  rw [add_sub_cancel_left, abs_of_nonneg (sub_nonneg.mpr ((exitAngle_mem ht).2.trans ht.1))]

theorem exitState_guard (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M)) :
    |q.φ - (exitState M p).φ| ≤ (exitState M p).t - q.t := by
  have hle := mixed_le_exitAngle hf (mul_neg_of_pos_of_neg ep eq) ht
  have ha := (exitState_alpha hf.1 ep ht).trans hf.2.2.2.1
  have he := e_eq_neg_sin_of_nonpos hf.2.1 eq.le
  change (exitState M p).φ + -sin (exitAngle M p.t) = q.φ + q.e at ha
  have hd : q.φ - (exitState M p).φ = sin q.t - sin (exitAngle M p.t) := by
    linarith only [ha, he]
  rw [hd]
  exact (abs_sin_sub_sin_le _ _).trans_eq
    ((abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr hle)))

theorem exitState_faces (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M)) :
    ClosedFace p (exitState M p) ∧ ClosedFace (exitState M p) q := by
  have g₁ := (exitState_tight ht).le
  have g₂ := exitState_guard hf ep eq ht
  have ha := exitState_alpha hf.1 ep ht
  have hp := ((closedPriced_iff p).mp hf.1).1
  have hq := ((closedPriced_iff q).mp hf.2.1).1
  rw [← hf.2.2.1] at hq
  have hc := closedAngles_between hp hq g₁ g₂
  have hs := sin_nonneg_of_nonneg_of_le_pi hc.2.1.1 hc.2.1.2
  have hr : (exitState M p).IsClosedPriced :=
    (closedPriced_iff _).mpr ⟨hc, (abs_neg _).trans (abs_of_nonneg hs)⟩
  exact ⟨⟨hf.1, hr, rfl, ha.symm, g₁⟩, ⟨hr, hf.2.1, hf.2.2.1, ha.trans hf.2.2.2.1, g₂⟩⟩

theorem exitState_eq_iff_tight (hf : ClosedFace p q) (ep : 0 < p.e) (eq : q.e < 0)
    (ht : p.t ∈ Icc (T M) (F M)) :
    exitState M p = q ↔ |q.φ - p.φ| = p.t - q.t := by
  rw [mixed_tight_iff hf (mul_neg_of_pos_of_neg ep eq) ht]
  constructor
  · intro h
    exact (congrArg PhysState.t h).symm
  intro h
  change q.t = (exitState M p).t at h
  have hg := exitState_guard hf ep eq ht
  rw [h, sub_self, abs_nonpos_iff, sub_eq_zero] at hg
  change exitState M p = ⟨q.φ, q.t, q.e, q.h⟩
  rw [e_eq_neg_sin_of_nonpos hf.2.1 eq.le, hg, h, ← hf.2.2.1]
  rfl

end

end DelaunayDirect.MixedFaces
