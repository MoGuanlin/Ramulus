import DelaunayDirect.MinimalFailure.ScaledMoves

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled
noncomputable section

namespace Projection

variable {f e w v : ℝ} {s r t : PhysState}

def clip (f u : ℝ) := max (-f) (min f u)

theorem clip_bound (hf : 0 ≤ f) (u : ℝ) : |clip f u| ≤ f :=
  abs_le.mpr ⟨le_max_left .., max_le (neg_le_self hf) (min_le_left ..)⟩

theorem distance_split (he : |e| ≤ f) (u : ℝ) :
    |e - u| = |clip f u - u| + |clip f u - e| := by
  obtain ⟨lo, hi⟩ := abs_le.mp he
  rcases le_total u (-f) with h | h
  · rw [clip, max_eq_left ((min_le_right _ _).trans h), abs_of_nonneg (sub_nonneg.mpr (h.trans lo)),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr lo)]
    ring
  rcases le_total u f with k | k
  · rw [clip, min_eq_right k, max_eq_right h, sub_self, abs_zero, zero_add, abs_sub_comm]
  rw [clip, min_eq_left k, max_eq_right (lo.trans hi), abs_of_nonpos (sub_nonpos.mpr (hi.trans k)),
    abs_of_nonpos (sub_nonpos.mpr k), abs_of_nonneg (sub_nonneg.mpr hi)]
  ring

def relabel (s : PhysState) (e : ℝ) : PhysState := { s with e := e }

def label (s r : PhysState) := clip (sin r.t) (s.e - (r.φ - s.φ))

def destination (s r : PhysState) := relabel r (label s r)

def carry (w v : ℝ) (r t : PhysState) := relabel t (D (w, r) / v)

theorem closed (hs : ClosedState s) (he : |e| ≤ sin s.t) : ClosedState (relabel s e) :=
  ⟨hs.φ₀, hs.φπ, hs.t₀, hs.tπ, he, hs.lower, hs.upper⟩

theorem label_bound (hr : ClosedState r) (s : PhysState) : |label s r| ≤ sin r.t :=
  clip_bound ((abs_nonneg _).trans hr.label) _

theorem exit_label (hr : ClosedState r) (hx : r.t = 0) (s : PhysState) :
    r.e = label s r := by
  have old := hr.label
  have new := label_bound hr s
  rw [hx, sin_zero, abs_nonpos_iff] at old new
  exact old.trans new.symm

theorem face (h : ClosedMove (.face w s r)) : ClosedMove (.face w s (destination s r)) := by
  obtain ⟨hw, hs, hr, hh, hg⟩ := h
  exact ⟨hw, hs, closed hr (label_bound hr s), hh, hg⟩

theorem trial (h : ClosedTrial w v r t) (he : |e| ≤ sin r.t) :
    ClosedTrial w v (relabel r e) (carry w v (relabel r e) t) := by
  obtain ⟨hw, hv, hr, ht, pr, pt, hφ, order, width, _, height⟩ := h
  have bound : |w * e / v| ≤ sin t.t := by
    rw [abs_div, abs_of_pos hv, div_le_iff₀ hv, abs_mul, abs_of_pos hw, mul_comm (sin t.t),
      ← width]
    exact mul_le_mul_of_nonneg_left he hw.le
  exact ⟨hw, hv, closed hr he, closed ht bound, pr, pt, hφ, order, width,
    (mul_div_cancel₀ (w * e) hv.ne').symm, height⟩

theorem penalty_drop (hw : 0 ≤ w) (hr : ClosedState r) (s : PhysState) :
    w * |r.alpha - s.alpha| = w * |(destination s r).alpha - s.alpha| +
      |D (w, destination s r) - D (w, r)| := by
  have residual (e : ℝ) : r.φ + e - (s.φ + s.e) = e - (s.e - (r.φ - s.φ)) := by ring
  simp only [D, destination, relabel, PhysState.alpha, residual, ← mul_sub, abs_mul,
    abs_of_nonneg hw, ← mul_add]
  exact congrArg (w * ·) (distance_split hr.label _)

theorem penalty_increase_le (hv : 0 ≤ v) (t s : PhysState) (e : ℝ) :
    v * |s.alpha - (relabel t e).alpha| ≤ v * |s.alpha - t.alpha| +
      |D (v, relabel t e) - D (v, t)| := by
  have bound := abs_sub_le s.alpha t.alpha (relabel t e).alpha
  rw [abs_sub_comm t.alpha, show (relabel t e).alpha - t.alpha = e - t.e by
    simp [PhysState.alpha, relabel]] at bound
  simp only [D, relabel, ← mul_sub, abs_mul, abs_of_nonneg hv, ← mul_add]
  exact mul_le_mul_of_nonneg_left bound hv

theorem pair_gain (h : ClosedTrial w v r t) (s u : PhysState) :
    let r' := destination s r
    let t' := carry w v r' t
    w * faceGain s r + v * faceGain t u ≤ w * faceGain s r' + v * faceGain t' u := by
  intro r' t'
  have ht : ClosedTrial w v r' t' := trial h (label_bound h.2.2.1 s)
  have drop : w * |r.alpha - s.alpha| = w * |r'.alpha - s.alpha| +
      |D (w, r') - D (w, r)| := penalty_drop h.1.le h.2.2.1 s
  have cost : v * |u.alpha - t'.alpha| ≤ v * |u.alpha - t.alpha| +
      |D (v, t') - D (v, t)| := penalty_increase_le h.2.1.le t u _
  rw [← ht.equations.label, ← h.equations.label] at cost
  simp only [faceGain, show r'.t = r.t from rfl, show t'.t = t.t from rfl, mul_sub]
  linarith only [drop, cost]

theorem change_le (hs : ClosedState s) (hg : |r.φ - s.φ| ≤ s.t - r.t) :
    |label s r - s.e| ≤ s.t - r.t := by
  have hsin := abs_sin_sub_sin_le s.t r.t
  rw [abs_of_nonneg ((abs_nonneg _).trans hg)] at hsin
  have hf := (le_abs_self _).trans hsin
  obtain ⟨lo, hi⟩ := abs_le.mp hs.label
  obtain ⟨left, right⟩ := abs_le.mp hg
  rw [label, clip, abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
    max_le (by linarith) (min_le_of_right_le (by linarith))⟩

end Projection
end
end DelaunayDirect.MinimalFailure
