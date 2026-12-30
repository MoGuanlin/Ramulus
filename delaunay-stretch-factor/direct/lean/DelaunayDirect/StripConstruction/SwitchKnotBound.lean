import DelaunayDirect.StripConstruction.SwitchKnotCalculus
import DelaunayDirect.StripConstruction.SwitchReturn

namespace DelaunayDirect.StripConstruction.SwitchRun

open Real Set DirectModel

variable {b ρ u : ℝ}

theorem knotGap_at_b (hb : 0 < b) (h1 : b ≤ 1) : knotGap b (d_ratio b) b = 0 := by
  have hs := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_gt_three])
  have ht := sin_T_pos hb h1
  have hsum := (return_angles hb h1).2.2.2
  rw [knotGap, Q₀_of_ne_zero hb.ne', return_root_eq hb h1, sub_self, zero_mul, add_zero,
    sub_eq_zero, d_ratio]
  field_simp
  linarith only [hsum]

theorem knotGap_at_zero (hb : 0 < b) (h1 : b ≤ 1) : knotGap b (d_ratio b) 0 < 0 := by
  have ht := sin_T_pos hb h1
  have hsum := (return_angles hb h1).2.2.2
  rw [knotGap, Q₀_zero, one_mul, return_root_eq hb h1, sub_zero, sub_neg, d_ratio]
  field_simp
  linarith only [hsum, mul_sin_R_lt hb h1]

theorem knotGap_nonpos_at_d (hb : 0 < b) (h1 : b ≤ 1) (hu : u ∈ Icc 0 b) :
    knotGap b (d_ratio b) u ≤ 0 := by
  have hc := convexOn_knotGap (show b ≤ π / 2 by linarith [pi_gt_three]) (d_ratio b)
  exact (hc.le_max_of_mem_Icc (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hu).trans
    (max_le (knotGap_at_zero hb h1).le (knotGap_at_b hb h1).le)

theorem knotGap_nonpos (hb : 0 < b) (h1 : b ≤ 1) (hu : u ∈ Icc 0 b)
    (hd : d_ratio b ≤ ρ) (hρ : ρ < cos b) : knotGap b ρ u ≤ 0 := by
  have h := (knotGap_strictAntiOn h1 hu).antitoneOn (hd.trans_lt hρ) hρ hd
  exact h.trans (knotGap_nonpos_at_d hb h1 hu)

variable {m : ℕ} (w : SwitchRun m) (e : ActiveEdge)

theorem length_div_lt_of_d_ratio_le (hd : d_ratio w.b ≤ w.ratio e)
    (hρ : w.ratio e < cos w.b) : w.length e / e.D < 1 + w.ratio e := by
  refine w.length_div_lt_of_knot_lt e fun j => ?_
  obtain ⟨hu, hub⟩ := w.knot_mem e j
  exact (w.pathLength_knot_lt e j).trans_le (sub_nonpos.mp
    (knotGap_nonpos w.b_mem.1 w.b_mem.2 ⟨hu.le, hub⟩ hd hρ))

theorem ratio_lt_d_ratio (h : e.D + (w.finish e).D ≤ w.length e) :
    w.ratio e < d_ratio w.b := by
  by_contra! hd
  obtain ⟨_, he, hb, hc⟩ := w.ratio_bounds e h
  have hlt := w.length_div_lt_of_d_ratio_le e hd (he.trans_lt (hb.trans_lt hc))
  have hs := div_le_div_of_nonneg_right h e.pos.le
  rw [add_div, div_self e.pos.ne', ← ratio] at hs
  exact hlt.not_ge hs

end DelaunayDirect.StripConstruction.SwitchRun
