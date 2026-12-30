import DelaunayChains.LimitFigure.RunFlow

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

theorem increment_le_of_deriv_le {a g x : ℝ} {f f' k k' : ℝ → ℝ}
    (hf : ∀ u ∈ Icc a g, HasDerivWithinAt f (f' u) (Icc a g) u)
    (hk : ∀ u ∈ Icc a g, HasDerivWithinAt k (k' u) (Icc a g) u)
    (hle : ∀ u ∈ Icc a g, f' u ≤ k' u) (hx : x ∈ Icc a g) :
    f x - f a ≤ k x - k a := by
  have hd (u) (hu : u ∈ Icc a g) := (hk u hu).sub (hf u hu)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a g)
    (f' := fun u => k' u - f' u) (HasDerivWithinAt.continuousOn hd)
    (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
    (fun u hu => sub_nonneg.mpr (hle u (interior_subset hu)))
  have h : k a - f a ≤ k x - f x := hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  linarith only [h]

variable {b u : ℝ}

theorem runSpeed_le (hb : 0 ≤ b) (hu : u ∈ Icc (56 / 100 : ℝ) (88 / 100)) :
    runSpeed b u ≤ 2 * b := by
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have he := ell_pos hu'
  have hl : 25 / 53 ≤ ell u := by
    nlinarith [ell_sq hu', pow_le_pow_left₀ hu'.1.le hu.2 2]
  have hi : 1 / ell u ≤ 53 / 25 := (div_le_iff₀ he).mpr (by linarith)
  calc
    runSpeed b u ≤ b / u * (2 * u) :=
      mul_le_mul_of_nonneg_left (by linarith [hu.1]) (div_nonneg hb hu'.1.le)
    _ = 2 * b := by rw [mul_left_comm, div_mul_cancel₀ _ hu'.1.ne']

theorem runSpeed_div_height (hb : 0 < b) (hu : u ∈ Icc (56 / 100 : ℝ) (88 / 100)) :
    runSpeed b u / b ∈ Ioc (0 : ℝ) 2 :=
  ⟨div_pos (runSpeed_pos hb ⟨by linarith [hu.1], by linarith [hu.2]⟩) hb,
    (div_le_iff₀ hb).mpr (runSpeed_le hb.le hu)⟩

variable {C a g x y : ℝ} {s h X F : ℝ → ℝ}

theorem IsRun.height_strictAntiOn (R : IsRun C a g s h X F) (hh : 0 < h a) :
    StrictAntiOn h (Icc a g) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun u => -(h u / s u)) (convex_Icc a g)
    (fun u hu => (R.flow u hu).height.continuousWithinAt)
    (fun u hu => (R.flow u (interior_subset hu)).height.mono interior_subset) ?_
  intro u hu
  have hi := interior_subset hu
  exact neg_neg_of_pos (div_pos (R.height_pos hh u hi) (R.control u hi).mem_Ioo.1)

theorem IsRun.label_strictMonoOn (R : IsRun C a g s h X F) (hh : 0 < h a) :
    StrictMonoOn F (Icc a g) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun u => runSpeed (h u) (s u))
    (convex_Icc a g) (fun u hu => (R.flow u hu).label.continuousWithinAt)
    (fun u hu => (R.flow u (interior_subset hu)).label.mono interior_subset) ?_
  intro u hu
  have hi := interior_subset hu
  exact runSpeed_pos (R.height_pos hh u hi) (R.control u hi).mem_Ioo

theorem IsRun.increments (R : IsRun C a g s h X F) (hh : 0 < h a)
    (hx : x ∈ Icc a g) (hy : y ∈ Icc a g) (hxy : x ≤ y) :
    |X y - X x| ≤ F y - F x ∧ F y - F x ≤ 2 * h x * (y - x) := by
  have hI : Icc x y ⊆ Icc a g := Icc_subset_Icc hx.1 hy.2
  have iv := (R.continuous_speed.mono hI).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) hxy
  obtain ⟨hX, hF⟩ := R.displacements hx hy hxy
  rw [hX, hF]
  constructor
  · have iX := (R.continuous_horizontal_velocity.mono hI).abs.intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hxy
    refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans
      (intervalIntegral.integral_mono_on hxy iX iv ?_)
    intro u hu
    have hv := runSpeed_pos (R.height_pos hh u (hI hu)) (R.control u (hI hu)).mem_Ioo
    rw [abs_mul, abs_of_pos hv]
    exact mul_le_of_le_one_right hv.le (abs_sin_le_one _)
  · calc
      _ ≤ ∫ _ in x..y, 2 * h x := by
        refine intervalIntegral.integral_mono_on hxy iv intervalIntegrable_const ?_
        intro u hu
        have hux := (R.height_strictAntiOn hh).antitoneOn hx (hI hu) hu.1
        exact (runSpeed_le (R.height_pos hh u (hI hu)).le (R.control u (hI hu)).1).trans
          (mul_le_mul_of_nonneg_left hux zero_le_two)
      _ = 2 * h x * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem runFlow_bounds {p : RunState} (hp : 0 < p.h) (hc : ContinuousOn s (Icc a g))
    (hs : ∀ u ∈ Icc a g, IsControl C u (s u)) (hx : x ∈ Icc a g) :
    let r := runFlow a s p x
    0 < r.h ∧ r.h ≤ p.h ∧ |r.X - p.X| ≤ r.F - p.F ∧ r.F - p.F ≤ 2 * p.h * (x - a) := by
  have R := runFlow_isRun p hc hs
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hp' : 0 < (runFlow a s p a).h := by simpa using hp
  have hle := (R.height_strictAntiOn hp').antitoneOn ha hx hx.1
  have hd := R.increments hp' ha hx hx.1
  exact ⟨runHeight_pos hp a s x, by simpa using hle, by simpa using hd⟩

theorem run_span_le (fig : LimitFigureBounds) (ha : a ∈ J_anchor fig.H)
    (hg : g ∈ J_anchor fig.H) : g - a ≤ 456 / 1000 := by
  have hg' := hg.2
  unfold g0_center at hg'
  linarith [ha.1, fig.hH_bounds.2]

theorem IsRun.label_sub_lt_height (R : IsRun C a g s h X F) (hh : 0 < h a)
    (fig : LimitFigureBounds) (hI : Icc a g ⊆ J_anchor fig.H) (hx : x ∈ Icc a g) :
    F x - F a < h a := by
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  refine (R.increments hh ha hx hx.1).2.trans_lt ?_
  linarith only [hh, mul_le_mul_of_nonneg_left (run_span_le fig (hI ha) (hI hx)) hh.le]

end

end DelaunayChains.LimitFigure
