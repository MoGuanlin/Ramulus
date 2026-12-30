import DelaunayDirect.SignChanges.MixedSigns
import DelaunayDirect.Interfaces

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ProfileGrid

noncomputable section

variable {s v w : PhysState}

theorem closedPriced_iff :
    s.IsClosedPriced ↔ s.φ ∈ Icc 0 π ∧ s.t ∈ Icc 0 π ∧ |s.e| = sin s.t ∧
      s.h ∈ Icc (cos (s.φ + s.t)) (cos (s.φ - s.t)) := by
  constructor
  · rintro (⟨hp, hq, ht, he, hh⟩ | ⟨hp, hq, ht, he, hh⟩ | ⟨hp, hq, ht, hu, he, hh⟩)
    · exact ⟨⟨hp, hq⟩, by rw [ht]; exact right_mem_Icc.mpr pi_pos.le,
        by simp [ht, he], by simp [ht, hh, cos_add_pi, cos_sub_pi]⟩
    · exact ⟨⟨hp, hq⟩, by rw [ht]; exact left_mem_Icc.mpr pi_pos.le,
        by simp [ht, he], by simp [ht, hh]⟩
    · exact ⟨⟨hp, hq⟩, ⟨ht.le, hu.le⟩, he, hh⟩
  · rintro ⟨⟨hp, hq⟩, ⟨ht, hu⟩, he, hl, hr⟩
    rcases hu.eq_or_lt with hπ | hπ
    · rw [hπ, cos_add_pi] at hl
      rw [hπ, cos_sub_pi] at hr
      exact .inl ⟨hp, hq, hπ, by simpa [hπ] using he, le_antisymm hr hl⟩
    rcases ht.eq_or_lt with h₀ | h₀
    · rw [← h₀, add_zero] at hl
      rw [← h₀, sub_zero] at hr
      exact .inr (.inl ⟨hp, hq, h₀.symm, by simpa [← h₀] using he, le_antisymm hr hl⟩)
    exact .inr (.inr ⟨hp, hq, h₀, hπ, he, hl, hr⟩)

structure ClosedFace (s v : PhysState) : Prop where
  src : s.IsClosedPriced
  dst : v.IsClosedPriced
  height : v.h = s.h
  alpha : v.alpha = s.alpha
  guard : |v.φ - s.φ| ≤ s.t - v.t

theorem ClosedFace.of_physical (hs : s.IsPriced) (hv : v.IsPriced)
    (h : IsFaceStep s v) (ha : v.alpha = s.alpha) : ClosedFace s v :=
  ⟨hs.isClosedPriced, hv.isClosedPriced, h.2.2.1.symm, ha, h.2.2.2⟩

theorem ClosedFace.to_physical (h : ClosedFace s v) (hs : s.IsPriced) (hv : v.IsPriced) :
    IsFaceStep s v := by
  have phys {x : PhysState} (hx : x.IsPriced) : x.IsPhysical :=
    hx.imp_right fun k => k.imp_right And.left
  exact ⟨phys hs, phys hv, h.height.symm, h.guard⟩

theorem ClosedFace.time (h : ClosedFace s v) : v.t ≤ s.t :=
  sub_nonneg.mp ((abs_nonneg _).trans h.guard)

theorem ClosedFace.sat (h : ClosedFace s v) (hv : 0 < v.t) (hs : s.t < π) :
    SatFace s v := by
  obtain ⟨ps, _, es, bs⟩ := closedPriced_iff.mp h.src
  obtain ⟨pv, _, ev, bv⟩ := closedPriced_iff.mp h.dst
  exact ⟨⟨ps, ⟨hv.trans_le h.time, hs⟩, es, bs⟩, ⟨pv, ⟨hv, h.time.trans_lt hs⟩, ev, bv⟩,
    h.height, h.alpha, h.guard⟩

theorem ClosedFace.apex_sign (h : ClosedFace s v) (ha : s.t = π ∨ v.t = 0) :
    ∃ z : ℝ, |z| = 1 ∧ s.e = z * sin s.t ∧ v.e = z * sin v.t := by
  have sign {x : PhysState} (hx : x.IsClosedPriced) : ∃ z : ℝ, |z| = 1 ∧ x.e = z * sin x.t := by
    rcases eq_or_eq_neg_of_abs_eq (closedPriced_iff.mp hx).2.2.1 with he | he
    · exact ⟨1, abs_one, by rw [one_mul, he]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, he]⟩
  rcases ha with hπ | h₀
  · obtain ⟨z, hz, hv⟩ := sign h.dst
    exact ⟨z, hz, by simpa [hπ] using (closedPriced_iff.mp h.src).2.2.1, hv⟩
  · obtain ⟨z, hz, hs⟩ := sign h.src
    exact ⟨z, hz, hs, by simpa [h₀] using (closedPriced_iff.mp h.dst).2.2.1⟩

theorem strictMonoOn_sub_sin : StrictMonoOn (fun x => x - sin x) (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_id.sub continuous_sin).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl hx.2.le hx.1
  rw [cos_zero] at h
  have hd : HasDerivAt (fun y => y - sin y) (1 - cos x) x :=
    (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)
  rw [hd.deriv]
  exact sub_pos.mpr h

theorem same_sign_guard_lt {z : ℝ} (hz : |z| = 1) (hs : s.e = z * sin s.t)
    (hv : v.e = z * sin v.t) (ha : v.alpha = s.alpha) (ts : s.t ∈ Icc 0 π)
    (tv : v.t ∈ Icc 0 π) (ht : v.t < s.t) : |v.φ - s.φ| < s.t - v.t := by
  rw [PhysState.alpha, PhysState.alpha, hs, hv] at ha
  rw [show v.φ - s.φ = z * (sin s.t - sin v.t) by linarith only [ha],
    abs_mul, hz, one_mul, abs_lt]
  exact ⟨by linarith only [strictMonoOn_add_sin tv ts ht],
    by linarith only [strictMonoOn_sub_sin tv ts ht]⟩

theorem ClosedFace.strict_between (h : ClosedFace s v) (he : |w.e| = sin w.t) (hh : w.h = s.h)
    (g₁ : |w.φ - s.φ| < s.t - w.t) (g₂ : |v.φ - w.φ| < w.t - v.t) :
    w.IsSaturated := by
  obtain ⟨ps, ts, _, bs⟩ := closedPriced_iff.mp h.src
  obtain ⟨pv, tv, _, bv⟩ := closedPriced_iff.mp h.dst
  let l := arccos s.h
  have hl : l ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hc : cos l = s.h := cos_arccos ((neg_one_le_cos _).trans bs.1) (bs.2.trans (cos_le_one _))
  obtain ⟨⟨a, _⟩, _, b⟩ := (rectangle_iff hl).mp ⟨ps, ts, by rw [hc]; exact bs⟩
  obtain ⟨⟨_, c⟩, d, _⟩ := (rectangle_iff hl).mp ⟨pv, tv, by rw [hc, ← h.height]; exact bv⟩
  obtain ⟨p, q⟩ := abs_lt.mp g₁
  obtain ⟨r, u⟩ := abs_lt.mp g₂
  have diff : |w.φ - w.t| < l :=
    abs_lt.mpr ⟨by linarith only [a, p], by linarith only [c, r]⟩
  have sum : |π - (w.φ + w.t)| < π - l :=
    abs_lt.mpr ⟨by linarith only [b, q], by linarith only [d, u]⟩
  have hi := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hl.2 diff
  have lo := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (sub_le_self π hl.1) sum
  rw [cos_abs, hc, ← hh] at hi
  rw [cos_abs, cos_pi_sub, cos_pi_sub, neg_lt_neg_iff, hc, ← hh] at lo
  exact ⟨⟨by linarith only [a, p, d, u], by linarith only [b, q, c, r],
    by linarith only [tv.1, g₂, abs_nonneg (v.φ - w.φ)],
    by linarith only [ts.2, g₁, abs_nonneg (w.φ - s.φ)], he.le, lo, hi⟩, he⟩

theorem ClosedFace.split_signed (h : ClosedFace s v) {z x : ℝ} (hz : |z| = 1)
    (hs : s.e = z * sin s.t) (hv : v.e = z * sin v.t) (hx : x ∈ Ioo v.t s.t) :
    ∃ w : PhysState, w.t = x ∧ w.e = z * sin x ∧ w.IsSaturated ∧ ClosedFace s w ∧ ClosedFace w v := by
  let w : PhysState := ⟨s.alpha - z * sin x, x, z * sin x, s.h⟩
  have ha : w.alpha = s.alpha := sub_add_cancel _ _
  have ha' := h.alpha.trans ha.symm
  have ts := (closedPriced_iff.mp h.src).2.1
  have tv := (closedPriced_iff.mp h.dst).2.1
  have tx : x ∈ Icc 0 π := ⟨tv.1.trans hx.1.le, hx.2.le.trans ts.2⟩
  have g₁ := same_sign_guard_lt hz hs rfl ha ts tx hx.2
  have g₂ := same_sign_guard_lt hz rfl hv ha' tx tv hx.1
  have he : |w.e| = sin w.t := by
    change |z * sin x| = sin x
    rw [abs_mul, hz, one_mul, abs_of_nonneg (sin_nonneg_of_mem_Icc tx)]
  have hw := h.strict_between he rfl g₁ g₂
  have hp := (ClosedSat.of_saturated hw).priced
  exact ⟨w, rfl, rfl, hw, ⟨h.src, hp, rfl, ha, g₁.le⟩, ⟨hp, h.dst, h.height, ha', g₂.le⟩⟩

def ClosedEndComparison (T : ℝ) (K : PhysState → ℝ) : Prop :=
  ∀ {s v}, ClosedFace s v → s.t ∈ Iic T ∪ Ici (π - T) → v.t ∈ Iic T ∪ Ici (π - T) →
    K v ≤ K s

variable {K K₀ : PhysState → ℝ}

theorem ClosedEndComparison.sat {T : ℝ} (ends : ClosedEndComparison T K) (h : SatFace s v) :
    s.t ∈ Iic T ∪ Ici (π - T) → v.t ∈ Iic T ∪ Ici (π - T) → K v ≤ K s :=
  ends ⟨h.src.priced, h.dst.priced, h.height, h.alpha, h.guard⟩

namespace FaceInputs

variable {M : MatchingRootBounds} {P : ProfileBounds M} {n : SignChangeBounds}
  {f : ℝ → ℝ} (d : FaceInputs n P f K K₀)

local notation "T" => r0_of M.a0
local notation "F" => (π - T)

include d

private theorem compare_on (D : PhysState → Prop) (sat : ∀ {w : PhysState}, w.IsSaturated → D w)
    (ends : ∀ {x y : PhysState}, ClosedFace x y → D x → D y →
      x.t ∈ Iic T ∪ Ici F → y.t ∈ Iic T ∪ Ici F → K y ≤ K x)
    (h : ClosedFace s v) (hs : D s) (hv : D v) : K v ≤ K s := by
  have hT : 0 < T := lt_trans (by norm_num) M.hr0_bounds.1
  have hF := F_lt_pi M
  have cases_end (t : ℝ) : t ∈ Iic T ∪ Ici F ∨ t ∈ Ioo T F := by
    by_cases e : t ∈ Iic T ∪ Ici F
    · exact .inl e
    exact .inr ⟨lt_of_not_ge fun a => e (.inl a), lt_of_not_ge fun b => e (.inr b)⟩
  rcases (closedPriced_iff.mp h.src).2.1.2.eq_or_lt with hπ | hsπ
  · have top : s.t ∈ Iic T ∪ Ici F := .inr (hF.le.trans_eq hπ.symm)
    rcases cases_end v.t with e | mid
    · exact ends h hs hv top e
    obtain ⟨z, hz, es, ev⟩ := h.apex_sign (.inl hπ)
    obtain ⟨w, hw, _, hwSat, first, second⟩ :=
      h.split_signed hz es ev (show F ∈ Ioo v.t s.t from ⟨mid.2, hF.trans_eq hπ.symm⟩)
    have near := ends first hs (sat hwSat) top (.inr hw.ge)
    exact (d.sat_face (second.sat (hT.trans mid.1) (hw.trans_lt hF))).trans near
  rcases (closedPriced_iff.mp h.dst).2.1.1.eq_or_lt with h₀ | hv₀
  · have bot : v.t ∈ Iic T ∪ Ici F := .inl (h₀.symm.trans_le hT.le)
    rcases cases_end s.t with e | mid
    · exact ends h hs hv e bot
    obtain ⟨z, hz, es, ev⟩ := h.apex_sign (.inr h₀.symm)
    obtain ⟨w, hw, _, hwSat, first, second⟩ :=
      h.split_signed hz es ev (show T ∈ Ioo v.t s.t from ⟨h₀.symm.trans_lt hT, mid.1⟩)
    have near := ends second (sat hwSat) hv (.inl hw.le) bot
    exact near.trans (d.sat_face (first.sat (hT.trans_eq hw.symm) hsπ))
  exact d.sat_face (h.sat hv₀ hsπ)

theorem closed_face (ends : ClosedEndComparison T K) (h : ClosedFace s v) : K v ≤ K s :=
  d.compare_on PhysState.IsClosedPriced (fun hw => (ClosedSat.of_saturated hw).priced)
    (fun g _ _ => ends g) h h.src h.dst

theorem face_mono (ends : ClosedEndComparison T K) (s v : PhysState)
    (hs : s.IsPriced) (hv : v.IsPriced) (h : IsFaceStep s v) (ha : v.alpha = s.alpha) :
    K v ≤ K s :=
  d.closed_face ends (.of_physical hs hv h ha)

theorem face_mono_of_endPrice (e : Interfaces.EndPriceContract M P)
    (agree : ∀ {x : PhysState}, x.IsPriced → x.t ∈ Iic T ∪ Ici F → K x = e.K_end x)
    (s v : PhysState) (hs : s.IsPriced) (hv : v.IsPriced) (h : IsFaceStep s v)
    (ha : v.alpha = s.alpha) : K v ≤ K s := by
  refine d.compare_on PhysState.IsPriced (fun hw => .inr (.inr hw)) ?_
    (.of_physical hs hv h ha) hs hv
  intro x y g hx hy ex ey
  rw [agree hx ex, agree hy ey]
  exact e.end_face_mono x y hx hy ex ey (g.to_physical hx hy) g.alpha

end FaceInputs

end

end DelaunayDirect.SignChanges
