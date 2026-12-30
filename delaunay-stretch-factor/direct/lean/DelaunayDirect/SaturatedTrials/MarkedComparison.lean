import DelaunayDirect.SaturatedTrials.MarkedTrial
import DelaunayDirect.SaturatedTrials.PatternMoves

namespace DelaunayDirect.SaturatedTrials.Wall

open DirectModel Real

noncomputable section

variable {s a b : PhysState} {V : ℝ}

def L (V : ℝ) (s : PhysState) := s.t - V * sin (arccos s.h) - |s.alpha - arccos s.h|

def W (V : ℝ) (s : PhysState) := s.t - π + V * sin (arccos s.h) + |s.alpha + arccos s.h - π|

theorem L_le_W (hV : 159 / 100 ≤ V) (s : PhysState) : L V s ≤ W V s := by
  have h := apex_bound (φ := arccos s.h) hV ⟨arccos_nonneg _, arccos_le_pi _⟩
  have tri := abs_sub_le (π - arccos s.h) s.alpha (arccos s.h)
  rw [abs_sub_comm (π - arccos s.h) s.alpha,
    show s.alpha - (π - arccos s.h) = s.alpha + arccos s.h - π by ring] at tri
  unfold L W
  linarith only [h, tri]

theorem Face.L_bound (f : Face a b) (V : ℝ) : faceGain a b + L V b ≤ L V a := by
  have tri := abs_sub_le a.alpha b.alpha (arccos b.h)
  rw [abs_sub_comm a.alpha b.alpha] at tri
  unfold faceGain L
  rw [f.height]
  linarith only [tri]

theorem Face.W_bound (f : Face a b) (V : ℝ) : faceGain a b + W V b ≤ W V a := by
  have tri := abs_sub_abs_le_abs_sub (b.alpha + arccos b.h - π) (a.alpha + arccos b.h - π)
  rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub] at tri
  unfold faceGain W
  rw [f.height]
  linarith only [tri]

private theorem label_bounds (hs : ClosedState s) : |s.e| ≤ s.t ∧ |s.e| ≤ π - s.t := by
  have h := sin_le (sub_nonneg.mpr hs.angle.2)
  rw [sin_pi_sub] at h
  exact ⟨hs.label.trans (sin_le hs.angle.1), hs.label.trans h⟩

theorem price_eq_L (V : ℝ) (hs : ClosedState s) (hn : ¬Horizontal s) (ho : Outgoing s) :
    price V s = L V s := by
  obtain ⟨hl, hu⟩ := abs_le.mp (label_bounds hs).1
  unfold L PhysState.alpha
  rcases ho with h | h
  · rw [price_sub V hn (by rw [h, cos_section hs]), h, abs_of_nonneg (by linarith)]
    linarith
  · rw [price_add V hs hn (by rw [h, cos_section hs]), h, abs_of_nonpos (by linarith)]
    linarith

theorem price_eq_W (V : ℝ) (hs : ClosedState s) (hn : ¬Horizontal s) (hi : Incoming s) :
    price V s = W V s := by
  obtain ⟨hl, hu⟩ := abs_le.mp (label_bounds hs).2
  unfold W PhysState.alpha
  rcases hi with h | h
  · rw [price_sub V hn (by rw [h, cos_neg, cos_section hs]), h, sin_neg,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [price_add V hs hn (by rw [h, cos_two_pi_sub, cos_section hs]), h, sin_two_pi_sub,
      abs_of_nonneg (by linarith)]
    linarith

theorem extreme (V : ℝ) (hs : ClosedState s) (he : arccos s.h = 0 ∨ arccos s.h = π) :
    Marked s ∧ L V s = W V s := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := rectangle hs
  obtain ⟨hl, hu⟩ := abs_le.mp (label_bounds hs).1
  obtain ⟨hl', hu'⟩ := abs_le.mp (label_bounds hs).2
  have ha : 0 ≤ s.alpha ∧ s.alpha ≤ π := by
    unfold PhysState.alpha
    rcases he with h | h <;> constructor <;> linarith
  have hd := sub_nonpos.mpr ha.2
  rcases he with h | h
  · refine ⟨(marked_iff hs).mpr (.inr (.inl (by linarith))), ?_⟩
    rw [L, W, h, sin_zero, sub_zero, add_zero, abs_of_nonneg ha.1, abs_of_nonpos hd]
    ring
  · refine ⟨(marked_iff hs).mpr (.inr (.inr (by linarith))), ?_⟩
    rw [L, W, h, sin_pi, add_sub_cancel_right, abs_of_nonneg ha.1, abs_of_nonpos hd]
    ring

theorem price_bounds (hV : 159 / 100 ≤ V) (hs : ClosedState s) (hm : Marked s) :
    L V s ≤ price V s ∧ price V s ≤ W V s := by
  by_cases hh : Horizontal s
  · have ht := horizontal_angle hs hh
    have he : sin s.t = sin (arccos s.h) := by
      rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, sin_pi_sub]
    have hb := (hs.label.trans_eq he).trans (le_mul_of_one_le_left
      (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)) (by linarith : 1 ≤ V))
    rw [price_horizontal V hh]
    unfold L W PhysState.alpha
    rcases ht with ⟨hp, ht⟩ | ⟨hp, ht⟩
    · constructor <;> linarith [le_abs_self s.e, neg_le_abs (s.φ + s.e - arccos s.h),
        neg_le_abs (s.φ + s.e + arccos s.h - π)]
    · constructor <;> linarith [neg_le_abs s.e, le_abs_self (s.φ + s.e - arccos s.h),
        le_abs_self (s.φ + s.e + arccos s.h - π)]
  rcases (marked_iff hs).mp hm with hi | ho
  · rw [price_eq_W V hs hh hi]
    exact ⟨L_le_W hV s, le_rfl⟩
  · rw [price_eq_L V hs hh ho]
    exact ⟨le_rfl, L_le_W hV s⟩

private theorem Face.horizontal_gain (f : Face a b) (ha : Horizontal a) (hb : Horizontal b) :
    faceGain a b ≤ 0 := by
  by_cases hp : a.φ = b.φ
  · have ht : a.t = b.t := by
      have h := f.height
      rcases horizontal_angle f.start ha with ⟨p, t⟩ | ⟨p, t⟩ <;>
        rcases horizontal_angle f.finish hb with ⟨q, u⟩ | ⟨q, u⟩ <;>
        rw [h] at t <;> linarith [pi_pos]
    simp [faceGain, ht]
  have hd : |b.φ - a.φ| = π := by
    rcases ha with p | p <;> rcases hb with q | q <;> simp [p, q] at hp ⊢
  have hg := hd.symm.trans_le f.guard
  have he := abs_nonpos_iff.mp ((label_bounds f.start).2.trans (by linarith [f.finish.angle.1]))
  have he' := abs_nonpos_iff.mp ((label_bounds f.finish).1.trans (by linarith [f.start.angle.2]))
  simp only [faceGain, PhysState.alpha, he, he', add_zero, hd]
  linarith [f.start.angle.2, f.finish.angle.1]

theorem Face.passes (f : Face a b) (hV : 159 / 100 ≤ V) (ma : Marked a) (mb : Marked b) :
    faceGain a b + price V b ≤ price V a := by
  have viaW (hn : ¬Horizontal a) (hi : Incoming a) :
      faceGain a b + price V b ≤ price V a := by
    rw [price_eq_W V f.start hn hi]
    exact (add_le_add_right (price_bounds hV f.finish mb).2 _).trans (f.W_bound V)
  have viaL (hn : ¬Horizontal b) (ho : Outgoing b) :
      faceGain a b + price V b ≤ price V a := by
    rw [price_eq_L V f.finish hn ho]
    exact (f.L_bound V).trans (price_bounds hV f.start ma).1
  by_cases ha : Horizontal a
  · by_cases hb : Horizontal b
    · rw [price_horizontal V ha, price_horizontal V hb, add_zero]
      exact f.horizontal_gain ha hb
    · exact viaL hb (f.outgoing (horizontal_sides f.start ha).2)
  rcases (marked_iff f.start).mp ma with hi | ho
  · exact viaW ha hi
  by_cases hb : Horizontal b
  · exact viaW ha (f.incoming (horizontal_sides f.finish hb).1)
  · exact viaL hb (f.outgoing ho)

def Valid : MoveStep → Prop
  | .face w a b => 0 < w ∧ Face a b
  | .trial w w' a b => Trial w w' a b

theorem Valid.of_physical {m : MoveStep} (h : m.IsValid) : Valid m := by
  cases m with
  | face w a b =>
    exact ⟨h.1, closed_of_physical h.2.1, closed_of_physical h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | trial w w' a b =>
    obtain ⟨hw, hw', ha, hb, hp, ho, hx, he, hh⟩ := h
    exact ⟨hw, hw', closed_of_physical (.inr (.inr ha)), closed_of_physical (.inr (.inr hb)),
      hp, ho, mul_pos hw (sin_pos_of_pos_of_lt_pi ha.2.2.1 ha.2.2.2.1), hx, he, hh⟩

theorem Valid.passes {m : MoveStep} (h : Valid m) (hV : 159 / 100 ≤ V)
    (ha : Marked m.src) (hb : Marked m.dst) :
    m.faceContrib - V * m.trialXContrib + m.dstWeight * price V m.dst ≤
      m.srcWeight * price V m.src := by
  cases m with
  | face w a b =>
    simpa [MoveStep.faceContrib, MoveStep.trialXContrib, MoveStep.srcWeight, MoveStep.dstWeight,
      MoveStep.src, MoveStep.dst, mul_add] using
      mul_le_mul_of_nonneg_left (h.2.passes hV ha hb) h.1.le
  | trial w w' a b =>
    change Trial w w' a b at h
    change 0 - V * (trialMu w w' a b * sin a.φ) + w' * price V b ≤ w * price V a
    rw [h.passes V (.inl ha), zero_sub, mul_assoc, neg_mul]

end

end DelaunayDirect.SaturatedTrials.Wall
