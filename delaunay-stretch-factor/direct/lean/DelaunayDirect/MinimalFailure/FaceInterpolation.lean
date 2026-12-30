import DelaunayDirect.MinimalFailure.PhysicalWords

namespace DelaunayDirect.MinimalFailure.FaceInterpolation
open DirectModel Real
noncomputable section

variable {s r : PhysState} {τ a : ℝ}

def point (s r : PhysState) (τ : ℝ) : PhysState :=
  ⟨(1 - τ) * s.φ + τ * r.φ, (1 - τ) * s.t + τ * r.t, (1 - τ) * s.e + τ * r.e, s.h⟩

theorem point_zero (s r : PhysState) : point s r 0 = s := by simp [point]

theorem point_one (hh : s.h = r.h) : point s r 1 = r := by simp [point, hh]

theorem alpha (ha : r.alpha = s.alpha) (τ : ℝ) : (point s r τ).alpha = s.alpha := by
  simp only [PhysState.alpha, point] at ha ⊢
  linear_combination τ * ha

theorem label (hs : ClosedState s) (hr : ClosedState r) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |(point s r τ).e| ≤ sin (point s r τ).t := by
  have hp := sub_nonneg.mpr hτ.2
  simp only [point]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hτ.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left hs.label hp)
    (mul_le_mul_of_nonneg_left hr.label hτ.1)).trans ?_
  exact strictConcaveOn_sin_Icc.concaveOn.2 ⟨hs.t₀, hs.tπ⟩ ⟨hr.t₀, hr.tπ⟩
    hp hτ.1 (sub_add_cancel _ _)

theorem rectangle (hs : ClosedState s) (ha : arccos s.h = a) :
    (|s.φ - s.t| ≤ a ∧ (|s.φ - s.t| = a → Marked s)) ∧
    (|π - (s.φ + s.t)| ≤ π - a ∧ (|π - (s.φ + s.t)| = π - a → Marked s)) := by
  obtain ⟨⟨u, v, p, q⟩, walls⟩ := hs.rectangle ha
  refine ⟨⟨abs_le.mpr ⟨u, v⟩, fun h => walls.mpr ?_⟩,
    ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun h => walls.mpr ?_⟩⟩
  · rcases (abs_eq (ha ▸ arccos_nonneg _)).mp h with e | e
    · exact .inr (.inl e)
    · exact .inl (.inl e)
  · rcases (abs_eq (sub_nonneg.mpr (ha ▸ arccos_le_pi _))).mp h with e | e
    · exact .inr (.inr (by linarith))
    · exact .inl (.inr (by linarith))

private theorem abs_lt_between {x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a)
    (hne : |x| = a → |y| = a → False) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    |(1 - τ) * x + τ * y| < a := by
  have hp := sub_pos.mpr hτ.2
  apply lt_of_le_of_lt (abs_add_le ..)
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hτ.1]
  calc
    _ < (1 - τ) * a + τ * a := by
      rcases hx.lt_or_eq with lt | eq
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt hp)
          (mul_le_mul_of_nonneg_left hy hτ.1.le)
      · rw [eq]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (hy.lt_of_ne (hne eq)) hτ.1) _
    _ = a := by ring

theorem strict_rectangle (hs : ClosedState s) (hr : ClosedState r) (hh : s.h = r.h)
    (hn : Marked s → Marked r → False) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let q := point s r τ
    |q.φ - q.t| < arccos s.h ∧ |π - (q.φ + q.t)| < π - arccos s.h := by
  obtain ⟨us, vs⟩ := rectangle hs rfl
  obtain ⟨ur, vr⟩ := rectangle hr (congrArg arccos hh.symm)
  refine ⟨?_, ?_⟩
  · convert abs_lt_between us.1 ur.1 (fun x y => hn (us.2 x) (ur.2 y)) hτ using 2
    simp only [point]
    ring
  · convert abs_lt_between vs.1 vr.1 (fun x y => hn (vs.2 x) (vr.2 y)) hτ using 2
    simp only [point]
    ring

theorem interior (hs : ClosedState s) (hr : ClosedState r) (hh : s.h = r.h)
    (hn : Marked s → Marked r → False) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (point s r τ).IsInterior := by
  obtain ⟨hu, hv⟩ := strict_rectangle hs hr hh hn hτ
  have hc := cos_arccos ((neg_one_le_cos _).trans hs.lower) (hs.upper.trans (cos_le_one _))
  have upper := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi _) hu
  have lower := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (sub_le_self π (arccos_nonneg _)) hv
  rw [cos_abs, hc] at upper
  rw [cos_abs, cos_pi_sub, cos_pi_sub, hc, neg_lt_neg_iff] at lower
  obtain ⟨hu₀, hu₁⟩ := abs_lt.mp hu
  obtain ⟨hv₀, hv₁⟩ := abs_lt.mp hv
  refine ⟨?_, ?_, ?_, ?_, label hs hr ⟨hτ.1.le, hτ.2.le⟩, lower, upper⟩ <;>
    linarith only [hu₀, hu₁, hv₀, hv₁]

theorem subface (hf : IsFaceStep s r) (hn : Marked s → Marked r → False)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    IsFaceStep (point s r x) (point s r y) := by
  obtain ⟨hs, hr, hh, guard⟩ := hf
  have physical (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : (point s r t).IsPhysical := by
    rcases ht.eq_or_lt with e | h
    · rwa [← e, point_zero]
    rcases ht'.eq_or_lt with e | h'
    · rwa [e, point_one hh]
    exact .inr (.inr (interior (.of_physical hs) (.of_physical hr) hh hn ⟨h, h'⟩))
  refine ⟨physical x hx (hxy.trans hy), physical y (hx.trans hxy) hy, rfl, ?_⟩
  calc
    _ = |(y - x) * (r.φ - s.φ)| := by congr 1; simp only [point]; ring
    _ ≤ (y - x) * (s.t - r.t) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact mul_le_mul_of_nonneg_left guard (sub_nonneg.mpr hxy)
    _ = _ := by simp only [point]; ring

end
end DelaunayDirect.MinimalFailure.FaceInterpolation
