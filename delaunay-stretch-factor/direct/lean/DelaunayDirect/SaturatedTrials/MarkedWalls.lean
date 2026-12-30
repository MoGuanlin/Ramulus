import DelaunayDirect.SaturatedTrials.ClosedPattern

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Set

noncomputable section

namespace Wall

variable {s a b : PhysState}

def Horizontal (s : PhysState) : Prop := s.φ = 0 ∨ s.φ = π

def Marked (s : PhysState) : Prop :=
  s.h = cos (s.φ - s.t) ∨ s.h = cos (s.φ + s.t)

open scoped Classical in
def price (V : ℝ) (s : PhysState) : ℝ :=
  if Horizontal s then 0 else
    if s.h = cos (s.φ - s.t) then -s.e - V * sin (s.φ - s.t)
    else s.e - V * sin (s.φ + s.t)

def Incoming (s : PhysState) : Prop :=
  s.φ - s.t = -arccos s.h ∨ s.φ + s.t = 2 * π - arccos s.h

def Outgoing (s : PhysState) : Prop :=
  s.φ - s.t = arccos s.h ∨ s.φ + s.t = arccos s.h

theorem cos_section (hs : ClosedState s) : cos (arccos s.h) = s.h :=
  cos_arccos ((neg_one_le_cos _).trans hs.height.1) (hs.height.2.trans (cos_le_one _))

private theorem folded {φ t : ℝ} (hφ : φ ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    |φ - t| ∈ Icc 0 π ∧ π - |π - (φ + t)| ∈ Icc 0 π := by
  have hv : |π - (φ + t)| ≤ π :=
    abs_le.mpr ⟨by linarith [hφ.2, ht.2], by linarith [hφ.1, ht.1]⟩
  exact ⟨⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith [hφ.2, ht.1],
    by linarith [ht.2, hφ.1]⟩⟩, sub_nonneg.mpr hv, sub_le_self _ (abs_nonneg _)⟩

theorem rectangle_iff {φ t η : ℝ} (hη : η ∈ Icc 0 π) :
    (φ ∈ Icc 0 π ∧ t ∈ Icc 0 π ∧ cos (φ + t) ≤ cos η ∧ cos η ≤ cos (φ - t)) ↔
      (-η ≤ φ - t ∧ φ - t ≤ η) ∧ η ≤ φ + t ∧ φ + t ≤ 2 * π - η := by
  have bounds (hp : φ ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
      (cos (φ + t) ≤ cos η ∧ cos η ≤ cos (φ - t)) ↔
        (-η ≤ φ - t ∧ φ - t ≤ η) ∧ η ≤ φ + t ∧ φ + t ≤ 2 * π - η := by
    obtain ⟨hu, hv⟩ := folded hp ht
    have u := strictAntiOn_cos.le_iff_ge hη hu
    have v := strictAntiOn_cos.le_iff_ge hv hη
    rw [cos_abs, abs_le] at u
    rw [cos_pi_sub, cos_abs, cos_pi_sub, neg_neg, le_sub_comm, abs_le] at v
    rw [u, v, and_comm]
    exact and_congr_right fun _ => by constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨hp, ht, h⟩
    exact (bounds hp ht).mp h
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have hp : φ ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    have ht : t ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    exact ⟨hp, ht, (bounds hp ht).mpr ⟨⟨h₁, h₂⟩, h₃, h₄⟩⟩

theorem rectangle (hs : ClosedState s) :
    (-arccos s.h ≤ s.φ - s.t ∧ s.φ - s.t ≤ arccos s.h) ∧
      arccos s.h ≤ s.φ + s.t ∧ s.φ + s.t ≤ 2 * π - arccos s.h :=
  (rectangle_iff ⟨arccos_nonneg _, arccos_le_pi _⟩).mp
    ⟨hs.direction, hs.angle, by rw [cos_section hs]; exact hs.height⟩

theorem marked_iff (hs : ClosedState s) : Marked s ↔ Incoming s ∨ Outgoing s := by
  obtain ⟨hu, hv⟩ := folded (φ := s.φ) (t := s.t) hs.direction hs.angle
  constructor
  · rintro (h | h)
    · have e := arccos_eq_of_eq_cos hu.1 hu.2 (by rw [cos_abs]; exact h : s.h = _)
      rcases (abs_eq (arccos_nonneg _)).mp e.symm with he | he
      · exact .inr (.inl he)
      · exact .inl (.inl he)
    · have e := arccos_eq_of_eq_cos hv.1 hv.2
        (by rw [cos_pi_sub, cos_abs, cos_pi_sub, neg_neg]; exact h : s.h = _)
      rcases (abs_eq (sub_nonneg.mpr (arccos_le_pi s.h))).mp
        (show |π - (s.φ + s.t)| = π - arccos s.h by linarith) with he | he
      · exact .inr (.inr (by linarith))
      · exact .inl (.inr (by linarith))
  · rintro ((h | h) | (h | h))
    · exact .inl (by rw [h, cos_neg, cos_section hs])
    · exact .inr (by rw [h, cos_two_pi_sub, cos_section hs])
    · exact .inl (by rw [h, cos_section hs])
    · exact .inr (by rw [h, cos_section hs])

theorem apex_guards (hs : ClosedState s) :
    |s.φ - (π - arccos s.h)| ≤ π - s.t ∧ |arccos s.h - s.φ| ≤ s.t - 0 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := rectangle hs
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem horizontal_angle (hs : ClosedState s) (hh : Horizontal s) :
    (s.φ = 0 ∧ s.t = arccos s.h) ∨ (s.φ = π ∧ s.t = π - arccos s.h) := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := rectangle hs
  rcases hh with h | h
  · exact .inl ⟨h, by linarith⟩
  · exact .inr ⟨h, by linarith⟩

theorem horizontal_sides (hs : ClosedState s) (h : Horizontal s) : Incoming s ∧ Outgoing s := by
  rcases horizontal_angle hs h with ⟨hp, ht⟩ | ⟨hp, ht⟩
  · exact ⟨.inl (by linarith), .inr (by linarith)⟩
  · exact ⟨.inr (by linarith), .inl (by linarith)⟩

structure Face (a b : PhysState) : Prop where
  start : ClosedState a
  finish : ClosedState b
  height : a.h = b.h
  guard : |b.φ - a.φ| ≤ a.t - b.t

theorem Face.monotone (f : Face a b) :
    a.φ - a.t ≤ b.φ - b.t ∧ b.φ + b.t ≤ a.φ + a.t := by
  obtain ⟨h, k⟩ := abs_le.mp f.guard
  constructor <;> linarith

theorem Face.incoming (f : Face a b) (h : Incoming b) : Incoming a := by
  obtain ⟨⟨h₁, _⟩, _, h₂⟩ := rectangle f.start
  obtain ⟨hu, hv⟩ := f.monotone
  unfold Incoming at h
  rw [← f.height] at h
  rcases h with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

theorem Face.outgoing (f : Face a b) (h : Outgoing a) : Outgoing b := by
  obtain ⟨⟨_, h₁⟩, h₂, _⟩ := rectangle f.finish
  obtain ⟨hu, hv⟩ := f.monotone
  unfold Outgoing at h
  rw [f.height] at h
  rcases h with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

theorem price_horizontal (V : ℝ) (h : Horizontal s) : price V s = 0 := ite_eq_left h

theorem price_sub (V : ℝ) (hn : ¬Horizontal s) (h : s.h = cos (s.φ - s.t)) :
    price V s = -s.e - V * sin (s.φ - s.t) := by rw [price, ite_eq_right hn, ite_eq_left h]

theorem price_add (V : ℝ) (hs : ClosedState s) (hn : ¬Horizontal s)
    (h : s.h = cos (s.φ + s.t)) : price V s = s.e - V * sin (s.φ + s.t) := by
  by_cases hu : s.h = cos (s.φ - s.t)
  · have hp := sin_pos_of_pos_of_lt_pi
      (hs.direction.1.lt_of_ne fun he => hn (.inl he.symm))
      (hs.direction.2.lt_of_ne fun he => hn (.inr he))
    rw [cos_add] at h
    rw [price_sub V hn hu, sin_add, sin_sub]
    rw [cos_sub] at hu
    have ht : sin s.t = 0 :=
      (mul_eq_zero.mp (show sin s.φ * sin s.t = 0 by linarith)).resolve_left hp.ne'
    have he := abs_nonpos_iff.mp (hs.label.trans_eq ht)
    simp [ht, he]
  · rw [price, ite_eq_right hn, ite_eq_right hu]

theorem apex (V : ℝ) (hs : ClosedState s) (ht : s.t = 0 ∨ s.t = π) :
    Marked s ∧ price V s = -V * cos s.t * sin s.φ := by
  have h : s.h = cos (s.φ - s.t) := hs.height.2.antisymm (by
    have he : cos (s.φ - s.t) = cos (s.φ + s.t) := by rcases ht with h | h <;> simp [h]
    exact he.trans_le hs.height.1)
  refine ⟨.inl h, ?_⟩
  by_cases hh : Horizontal s
  · rw [price_horizontal V hh]
    rcases hh with he | he <;> simp [he]
  have he : s.e = 0 := abs_nonpos_iff.mp (hs.label.trans (by rcases ht with e | e <;> simp [e]))
  rw [price_sub V hh h, he]
  rcases ht with e | e <;> simp [e]

theorem interior_of_unmarked (hs : ClosedState s) (hm : ¬Marked s) : s.IsInterior := by
  have hn : ¬Horizontal s := fun h => hm ((marked_iff hs).mpr (.inl (horizontal_sides hs h).1))
  have ht : ¬(s.t = 0 ∨ s.t = π) := fun h => hm (apex 0 hs h).1
  exact ⟨hs.direction.1.lt_of_ne (fun e => hn (.inl e.symm)),
    hs.direction.2.lt_of_ne (fun e => hn (.inr e)),
    hs.angle.1.lt_of_ne (fun e => ht (.inl e.symm)), hs.angle.2.lt_of_ne (fun e => ht (.inr e)),
    hs.label, hs.height.1.lt_of_ne (fun e => hm (.inr e.symm)),
    hs.height.2.lt_of_ne (fun e => hm (.inl e))⟩

end Wall

end

end DelaunayDirect.SaturatedTrials
