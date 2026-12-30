import DelaunayDirect.SaturatedTrials.MarkedWalls

namespace DelaunayDirect.SaturatedTrials.Wall

open DirectModel Real

structure Trial (w w' : ℝ) (a b : PhysState) : Prop where
  weight : 0 < w
  weight' : 0 < w'
  start : ClosedState a
  finish : ClosedState b
  direction : a.φ = b.φ
  order : a.t ≤ b.t
  positive : 0 < w * sin a.t
  width : w * sin a.t = w' * sin b.t
  label : w * a.e = w' * b.e
  height : w * (a.h - cos a.φ * cos a.t) = w' * (b.h - cos b.φ * cos b.t)

namespace Trial

variable {w w' : ℝ} {a b : PhysState}

theorem of_positive_width {F G : FaceData} (ha : ClosedState F.dst) (hb : ClosedState G.src)
    (ht : F.ClosedTrial G) (hx : 0 < F.w * sin F.dst.t) : Trial F.w G.w F.dst G.src := by
  have hw := pos_of_mul_pos_left hx (sin_nonneg_of_mem_Icc ha.angle)
  have hw' := pos_of_mul_pos_left (hx.trans_eq ht.width) (sin_nonneg_of_mem_Icc hb.angle)
  refine ⟨hw, hw', ha, hb, ht.direction, ht.order, hx, ht.width, ht.label, ?_⟩
  have hh := ht.height
  unfold FaceData.μ trialMu at hh
  rw [← ht.direction]
  linear_combination hh

theorem same_wall (t : Trial w w' a b) :
    (a.h = cos (a.φ - a.t) ↔ b.h = cos (b.φ - b.t)) ∧
    (a.h = cos (a.φ + a.t) ↔ b.h = cos (b.φ + b.t)) := by
  have cancel {x y : ℝ} (e : w * (a.h - x) = w' * (b.h - y)) : a.h = x ↔ b.h = y := by
    simpa [t.weight.ne', t.weight'.ne', sub_eq_zero] using
      (show w * (a.h - x) = 0 ↔ w' * (b.h - y) = 0 by rw [e])
  have hh := t.height
  rw [← t.direction] at hh ⊢
  constructor
  · apply cancel
    rw [cos_sub, cos_sub]
    linear_combination hh - sin a.φ * t.width
  · apply cancel
    rw [cos_add, cos_add]
    linear_combination hh + sin a.φ * t.width

theorem marked_iff (t : Trial w w' a b) : Marked a ↔ Marked b :=
  or_congr t.same_wall.1 t.same_wall.2

theorem physical (t : Trial w w' a b) (hm : ¬Marked a) : IsTrialStep w w' a b :=
  ⟨t.weight, t.weight', interior_of_unmarked t.start hm,
    interior_of_unmarked t.finish (mt t.marked_iff.mpr hm), t.direction, t.order,
    t.width, t.label, t.height⟩

theorem passes (t : Trial w w' a b) (V : ℝ) (hm : Marked a ∨ Marked b) :
    w * price V a = -V * trialMu w w' a b * sin a.φ + w' * price V b := by
  have hor : Horizontal a ↔ Horizontal b := by unfold Horizontal; rw [t.direction]
  by_cases ha : Horizontal a
  · rw [price_horizontal V ha, price_horizontal V (hor.mp ha)]
    rcases ha with h | h <;> simp [h]
  have hb := mt hor.mpr ha
  rcases hm.elim id t.marked_iff.mpr with h | h
  · rw [price_sub V ha h, price_sub V hb (t.same_wall.1.mp h), sin_sub, sin_sub,
      ← t.direction, trialMu]
    linear_combination -t.label + V * cos a.φ * t.width
  · rw [price_add V t.start ha h, price_add V t.finish hb (t.same_wall.2.mp h),
      sin_add, sin_add, ← t.direction, trialMu]
    linear_combination t.label - V * cos a.φ * t.width

end Trial

end DelaunayDirect.SaturatedTrials.Wall
