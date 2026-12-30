import DelaunayDirect.SignChanges.ExitInverse

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

private theorem cos_bound_iff {x l : ℝ} (hx : x ∈ Icc (-π) π) (hl : l ∈ Icc 0 π) :
    cos l ≤ cos x ↔ -l ≤ x ∧ x ≤ l := by
  rw [← cos_abs x, strictAntiOn_cos.le_iff_ge hl ⟨abs_nonneg x, abs_le.mpr hx⟩]
  exact abs_le

theorem rectangle_iff {φ t l : ℝ} (hl : l ∈ Icc 0 π) :
    (φ ∈ Icc 0 π ∧ t ∈ Icc 0 π ∧ cos l ∈ Icc (cos (φ + t)) (cos (φ - t))) ↔
      φ - t ∈ Icc (-l) l ∧ φ + t ∈ Icc l (2 * π - l) := by
  have bounds (hp : φ ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
      cos l ∈ Icc (cos (φ + t)) (cos (φ - t)) ↔
        φ - t ∈ Icc (-l) l ∧ φ + t ∈ Icc l (2 * π - l) := by
    have hd := cos_bound_iff (x := φ - t)
      (by constructor <;> linarith [hp.1, hp.2, ht.1, ht.2]) hl
    have hs := cos_bound_iff (x := π - (φ + t)) (l := π - l)
      (by constructor <;> linarith [hp.1, hp.2, ht.1, ht.2])
      ⟨sub_nonneg.mpr hl.2, sub_le_self _ hl.1⟩
    rw [cos_pi_sub, cos_pi_sub, neg_le_neg_iff] at hs
    simp only [mem_Icc, hd, hs]
    constructor
    · rintro ⟨⟨a, b⟩, d⟩
      exact ⟨d, by linarith, by linarith⟩
    · rintro ⟨d, a, b⟩
      exact ⟨⟨by linarith, by linarith⟩, d⟩
  constructor
  · rintro ⟨hp, ht, hh⟩
    exact (bounds hp ht).mp hh
  · intro h
    obtain ⟨⟨a, b⟩, c, d⟩ := h
    have hp : φ ∈ Icc 0 π := by constructor <;> linarith
    have ht : t ∈ Icc 0 π := by constructor <;> linarith
    exact ⟨hp, ht, (bounds hp ht).mpr ⟨⟨a, b⟩, c, d⟩⟩

structure ClosedSat (s : PhysState) : Prop where
  orientation : s.φ ∈ Icc 0 π
  angle : s.t ∈ Ioo 0 π
  label : |s.e| = sin s.t
  height : s.h ∈ Icc (cos (s.φ + s.t)) (cos (s.φ - s.t))

structure SatFace (s v : PhysState) : Prop where
  src : ClosedSat s
  dst : ClosedSat v
  height : v.h = s.h
  alpha : v.alpha = s.alpha
  guard : |v.φ - s.φ| ≤ s.t - v.t

variable {s v w : PhysState}

theorem ClosedSat.priced (h : ClosedSat s) : s.IsClosedPriced :=
  .inr (.inr ⟨h.orientation.1, h.orientation.2, h.angle.1, h.angle.2, h.label, h.height⟩)

theorem ClosedSat.of_saturated (h : s.IsSaturated) : ClosedSat s := by
  obtain ⟨⟨hp, hq, ht, hu, _, hl, hr⟩, he⟩ := h
  exact ⟨⟨hp.le, hq.le⟩, ⟨ht, hu⟩, he, hl.le, hr.le⟩

theorem SatFace.of_physical (hs : s.IsSaturated) (hv : v.IsSaturated)
    (h : IsFaceStep s v) (ha : v.alpha = s.alpha) : SatFace s v :=
  ⟨.of_saturated hs, .of_saturated hv, h.2.2.1.symm, ha, h.2.2.2⟩

theorem ClosedSat.sin_pos (h : ClosedSat s) : 0 < sin s.t :=
  sin_pos_of_pos_of_lt_pi h.angle.1 h.angle.2

theorem SatFace.time (h : SatFace s v) : v.t ≤ s.t :=
  sub_nonneg.mp ((abs_nonneg _).trans h.guard)

theorem SatFace.subfaces (h : SatFace s v) (ht : w.t ∈ Ioo 0 π)
    (he : |w.e| = sin w.t) (hh : w.h = s.h) (ha : w.alpha = s.alpha)
    (g₁ : |w.φ - s.φ| ≤ s.t - w.t) (g₂ : |v.φ - w.φ| ≤ w.t - v.t) :
    SatFace s w ∧ SatFace w v := by
  have hc := cos_arccos ((neg_one_le_cos _).trans h.src.height.1)
    (h.src.height.2.trans (cos_le_one _))
  have hl : arccos s.h ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  obtain ⟨⟨a, _⟩, _, b⟩ := (rectangle_iff (φ := s.φ) (t := s.t) hl).mp
    ⟨h.src.orientation, Ioo_subset_Icc_self h.src.angle, by rw [hc]; exact h.src.height⟩
  obtain ⟨⟨_, c⟩, d, _⟩ := (rectangle_iff (φ := v.φ) (t := v.t) hl).mp
    ⟨h.dst.orientation, Ioo_subset_Icc_self h.dst.angle, by rw [hc, ← h.height]; exact h.dst.height⟩
  obtain ⟨l, r⟩ := abs_le.mp g₁
  obtain ⟨p, q⟩ := abs_le.mp g₂
  obtain ⟨hw, _, hw'⟩ := (rectangle_iff (φ := w.φ) (t := w.t) hl).mpr
    ⟨⟨by linarith only [a, l], by linarith only [c, p]⟩,
      by linarith only [d, q], by linarith only [b, r]⟩
  rw [hc, ← hh] at hw'
  have mid : ClosedSat w := ⟨hw, ht, he, hw'⟩
  exact ⟨⟨h.src, mid, hh, ha, g₁⟩,
    ⟨mid, h.dst, h.height.trans hh.symm, h.alpha.trans ha.symm, g₂⟩⟩

def reflection (s : PhysState) : PhysState := ⟨π - s.φ, s.t, -s.e, -s.h⟩

def supplement (s : PhysState) : PhysState := ⟨s.φ, π - s.t, s.e, -s.h⟩

theorem ClosedSat.reflect (h : ClosedSat s) : ClosedSat (reflection s) := by
  refine ⟨⟨sub_nonneg.mpr h.orientation.2, sub_le_self _ h.orientation.1⟩, h.angle,
    (abs_neg _).trans h.label, ?_⟩
  dsimp only [reflection]
  rw [show π - s.φ + s.t = π - (s.φ - s.t) by ring, sub_sub, cos_pi_sub, cos_pi_sub]
  exact ⟨neg_le_neg h.height.2, neg_le_neg h.height.1⟩

theorem ClosedSat.supp (h : ClosedSat s) : ClosedSat (supplement s) := by
  refine ⟨h.orientation, ⟨sub_pos.mpr h.angle.2, sub_lt_self _ h.angle.1⟩,
    h.label.trans (sin_pi_sub _).symm, ?_⟩
  dsimp only [supplement]
  rw [show s.φ + (π - s.t) = π - (s.t - s.φ) by ring,
    show s.φ - (π - s.t) = -(π - (s.φ + s.t)) by ring, cos_neg, cos_pi_sub, cos_pi_sub,
    ← cos_neg (s.t - s.φ), neg_sub]
  exact ⟨neg_le_neg h.height.2, neg_le_neg h.height.1⟩

theorem SatFace.reflect (h : SatFace s v) : SatFace (reflection s) (reflection v) := by
  refine ⟨h.src.reflect, h.dst.reflect, congrArg Neg.neg h.height, ?_, ?_⟩
  · have ha := h.alpha
    unfold PhysState.alpha at ha
    dsimp only [reflection, PhysState.alpha]
    linarith only [ha]
  · dsimp only [reflection]
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact h.guard

theorem SatFace.supp (h : SatFace s v) : SatFace (supplement v) (supplement s) := by
  refine ⟨h.dst.supp, h.src.supp, congrArg Neg.neg h.height.symm, h.alpha.symm, ?_⟩
  dsimp only [supplement]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact h.guard

theorem ClosedSat.trial_coord (h : ClosedSat s) :
    ∃ u, |u| ≤ sin s.φ ∧ s.h = cos s.t * cos s.φ + sin s.t * u := by
  obtain ⟨lo, hi⟩ := h.height
  rw [cos_add] at lo
  rw [cos_sub] at hi
  refine ⟨(s.h - cos s.t * cos s.φ) / sin s.t, ?_, ?_⟩
  · rw [abs_le, le_div_iff₀ h.sin_pos, div_le_iff₀ h.sin_pos]
    constructor <;> linarith only [lo, hi]
  · rw [mul_div_cancel₀ _ h.sin_pos.ne', add_sub_cancel]

def positiveAt (α h t : ℝ) : PhysState := ⟨α - sin t, t, sin t, h⟩

theorem positiveAt_eq (he : s.e = sin s.t) : positiveAt s.alpha s.h s.t = s := by
  simp only [positiveAt, PhysState.alpha, ← he, add_sub_cancel_right]

theorem SatFace.positiveAt_dst (h : SatFace s v) (hv : v.e = sin v.t) :
    positiveAt s.alpha s.h v.t = v := by
  rw [← h.alpha, ← h.height, positiveAt_eq hv]

theorem positiveAt_guard (α h : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    |(positiveAt α h x).φ - (positiveAt α h y).φ| ≤ y - x := by
  dsimp only [positiveAt]
  rw [sub_sub_sub_cancel_left]
  exact (abs_sin_sub_sin_le y x).trans_eq (abs_of_nonneg (sub_nonneg.mpr hxy))

theorem SatFace.on_path (h : SatFace s v) (hs : s.e = sin s.t) (hv : v.e = sin v.t)
    {x y : ℝ} (hx : x ∈ Icc v.t s.t) (hy : y ∈ Icc v.t s.t) (hxy : x ≤ y) :
    SatFace (positiveAt s.alpha s.h y) (positiveAt s.alpha s.h x) := by
  have point (z : ℝ) (hz : z ∈ Icc v.t s.t) : ClosedSat (positiveAt s.alpha s.h z) := by
    have ht : z ∈ Ioo 0 π := ⟨h.dst.angle.1.trans_le hz.1, hz.2.trans_lt h.src.angle.2⟩
    have g₁ := positiveAt_guard s.alpha s.h hz.2
    have g₂ := positiveAt_guard s.alpha s.h hz.1
    rw [positiveAt_eq hs] at g₁
    rw [h.positiveAt_dst hv] at g₂
    exact (h.subfaces (w := positiveAt s.alpha s.h z) ht
      (abs_of_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2)) rfl (sub_add_cancel _ _) g₁ g₂).1.dst
  exact ⟨point y hy, point x hx, rfl, by simp [positiveAt, PhysState.alpha],
    positiveAt_guard _ _ hxy⟩

end

end DelaunayDirect.SignChanges
