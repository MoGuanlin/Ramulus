module

public import DelaunayDirect.UpperDirect.PhaseContinuation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set Filter
open scoped Topology

namespace ODERootData

variable (R : ODERootData)

def hSlope (r : ℝ) : ℝ := -R.U_star * sin (R.hPhase r)

theorem phaseCost_hPhase (x y : ℝ) :
    R.phaseCost y (R.hPhase x) = R.h x + R.hSlope x * (y - x) := by
  unfold h hSlope phaseCost
  ring

end ODERootData

namespace DirectUpperNumericCert

open ODERootData

variable {R : ODERootData} (C : DirectUpperNumericCert R) {x y r a : ℝ}
include C

theorem h_sub_mem (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    R.h y - R.h x ∈ Icc (R.hSlope y * (y - x)) (R.hSlope x * (y - x)) := by
  have hu := C.h_le_phaseCost hy (C.hPhase_mem hx)
  have hl := C.h_le_phaseCost hx (C.hPhase_mem hy)
  rw [R.phaseCost_hPhase] at hu hl
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

theorem slope_h_mem_of_lt (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hxy : x < y) : slope R.h x y ∈ Icc (R.hSlope y) (R.hSlope x) := by
  rw [slope_def_field, mem_Icc, le_div_iff₀ (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)]
  exact C.h_sub_mem hx hy

theorem slope_h_mem (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hne : x ≠ y) : slope R.h x y ∈ uIcc (R.hSlope x) (R.hSlope y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Icc_subset_uIcc' (C.slope_h_mem_of_lt hx hy h)
  · rw [slope_comm]
    exact Icc_subset_uIcc (C.slope_h_mem_of_lt hy hx h)

theorem continuousOn_hSlope : ContinuousOn R.hSlope (Icc (-1 : ℝ) 1) :=
  (continuous_sin.comp_continuousOn C.continuousOn_hPhase).const_mul _

theorem hasDerivWithinAt_h (hr : r ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt R.h (R.hSlope r) (Icc (-1 : ℝ) 1) r := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs := (C.continuousOn_hSlope r hr).tendsto.mono_left
    (nhdsWithin_mono r (sdiff_subset (t := {r})))
  have hb : ∀ᶠ y in 𝓝[Icc (-1 : ℝ) 1 \ {r}] r,
      slope R.h r y ∈ uIcc (R.hSlope r) (R.hSlope y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact C.slope_h_mem hr hy.1 (Ne.symm hy.2)
  exact hs.min_right.squeeze' hs.max_right (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem hSlope_of_le (hr : r ≤ R.profileD) : R.hSlope r = R.profileH := by
  rw [hSlope, C.hPhase_of_le hr, sin_neg, neg_mul_neg, profileH]

theorem hSlope_one : R.hSlope 1 = -R.profileH := by
  rw [hSlope, C.hPhase_one, neg_mul, profileH]

theorem antitoneOn_hSlope : AntitoneOn R.hSlope (Icc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  · exact nonempty_Icc.mp ⟨_, C.slope_h_mem_of_lt hx hy h⟩

theorem strictAntiOn_hSlope : StrictAntiOn R.hSlope (Icc R.profileD 1) := by
  intro x hx y hy hxy
  have hD : R.D ≤ π / 2 := by linarith [R.D_mem.2, two_le_pi]
  have hl := (neg_le_neg hD).trans (C.hPhase_mem (R.profileD_subset_positions hx)).1
  have hu := (C.hPhase_mem (R.profileD_subset_positions hy)).2.trans hD
  exact mul_lt_mul_of_neg_left
    (sin_lt_sin_of_lt_of_le_pi_div_two hl hu (C.strictMonoOn_hPhase hx hy hxy))
    (neg_neg_of_pos R.price_pos)

theorem abs_hSlope_le (hr : r ∈ Icc (-1 : ℝ) 1) : |R.hSlope r| ≤ R.profileH := by
  have hl := C.antitoneOn_hSlope hr (right_mem_Icc.mpr (neg_le_self zero_le_one)) hr.2
  have hu := C.antitoneOn_hSlope (left_mem_Icc.mpr (neg_le_self zero_le_one)) hr hr.1
  rw [C.hSlope_one] at hl
  rw [C.hSlope_of_le (neg_one_lt_zero.trans R.profileD_pos).le] at hu
  exact abs_le.mpr ⟨hl, hu⟩

theorem abs_h_sub_le (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |R.h x - R.h y| ≤ R.profileH * |x - y| := by
  have hb : ∀ r ∈ Icc (-1 : ℝ) 1, ‖R.hSlope r‖ ≤ R.profileH :=
    fun _ hr => (Real.norm_eq_abs _).trans_le (C.abs_hSlope_le hr)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hr => C.hasDerivWithinAt_h hr) hb hy hx

theorem h_sub_one_le (hr : r ∈ Icc (-1 : ℝ) 1) :
    R.h r - 1 ≤ R.profileH * (1 - r) := by
  have h := C.abs_h_sub_le hr (right_mem_Icc.mpr (neg_le_self zero_le_one))
  rw [C.h_one, abs_sub_comm r, abs_of_nonneg (sub_nonneg.mpr hr.2)] at h
  exact (le_abs_self _).trans h

theorem profileDifferential_h (ha : a ∈ Icc 0 (π / 2)) (hr : r ∈ Icc (-1 : ℝ) 1) :
    0 ≤ R.profileDifferential a r (R.h r) 0 (R.hSlope r) :=
  C.profileDifferential_phase ha (C.hPhase_mem hr) (C.le_combinedRho_hPhase hr)

theorem profileNegF_h (ha : a ∈ Icc 0 (π / 2)) (hr : r ∈ Icc R.profileD 1) :
    0.010 < R.profileNegF a r (R.hSlope r) (R.h r - r) := by
  have hm := R.profileD_subset_positions hr
  exact C.profileNegF_of_high_bounds ha hr (C.abs_hSlope_le hm) (C.h_le_profileLine hm)
    (C.h_sub_one_le hm)

theorem profileNegD_h (ha : a ∈ Icc 0 (π / 2)) (hr : r ∈ Icc R.profileD 1) :
    0 ≤ R.profileNegD a r (R.hSlope r) (R.h r - r) ∧
      (R.profileNegD a r (R.hSlope r) (R.h r - r) = 0 ↔ a = 0) :=
  R.profileNegD_sign ha (lt_trans (by norm_num) (C.profileNegF_h ha hr))

end DirectUpperNumericCert

end DelaunayDirect
