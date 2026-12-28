module

public import DelaunayDirect.NumericInterface.UpperSectorCombined
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {z y : ℝ}

theorem strictConvexOn_denom (z : ℝ) : StrictConvexOn ℝ univ (ODE.denom R.U_star z) := by
  have secant {a b : ℝ} (hab : a < b) :
      (ODE.denom R.U_star z b - ODE.denom R.U_star z a) / (b - a) =
        (2 + R.U_star * sin z) * (b + a) - 3 * R.U_star * cos z := by
    rw [div_eq_iff (sub_pos.mpr hab).ne']
    unfold ODE.denom
    ring
  apply strictConvexOn_of_slope_strict_mono_adjacent convex_univ
  intro x y w _ _ hxy hyw
  rw [secant hxy, secant hyw]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (add_lt_add hyw hxy) (R.leading_pos z)) _

theorem exists_denom_sign_change (hz : z ∈ Icc (-R.D) R.p) :
    ∃ a ∈ Ioo 0 (R.sigma z), ODE.denom R.U_star z a = 0 ∧
      (∀ x < a, 0 < ODE.denom R.U_star z x) ∧
      ∀ x ∈ Ioo a 1, ODE.denom R.U_star z x < 0 := by
  have hc : Continuous (ODE.denom R.U_star z) := by
    unfold ODE.denom
    fun_prop
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo' (R.state z hz).1.le hc.continuousOn
    ⟨R.denom_neg z hz, R.denom_zero_pos hz⟩
  have ha1 := ha.2.trans (R.state z hz).2
  have h1 : ODE.denom R.U_star z 1 < ODE.denom R.U_star z a := he.symm ▸ R.denom_one_neg hz
  have hB := R.strictConvexOn_denom z
  refine ⟨a, ha, he, ?_, ?_⟩
  · intro x hx
    exact he ▸ hB.convexOn.lt_left_of_right_lt (mem_univ x) (mem_univ 1)
      (Ioo_subset_openSegment ⟨hx, ha1⟩) h1
  · intro x hx
    have h := hB.lt_on_openSegment (mem_univ a) (mem_univ 1) ha1.ne (Ioo_subset_openSegment hx)
    rwa [max_eq_left h1.le, he] at h

def traceW (z y : ℝ) : ℝ := R.f z - y * deriv R.f z - ODE.F R.U_star z y

theorem traceW_zero (z : ℝ) : R.traceW z 0 = R.j z := by
  simp [traceW, ODE.F, ODE.c, j, sub_add_eq_sub_sub]

theorem traceW_sigma (hz : z ∈ Icc (-R.D) R.p) : R.traceW z (R.sigma z) = 0 :=
  sub_eq_zero.mpr (R.tangent hz)

theorem hasDerivAt_traceW (z : ℝ) (hy : |y| < 1) :
    HasDerivAt (R.traceW z) (-deriv R.f z - ODE.Fx R.U_star z y) y := by
  have h := ((hasDerivAt_id' y).mul_const (deriv R.f z)).const_sub (R.f z)
  exact (h.fun_sub (ODE.hasDerivAt_F_x R.U_star z hy)).congr_deriv (by rw [one_mul])

theorem hasDerivAt_traceW_sigma (hz : z ∈ Icc (-R.D) R.p) :
    HasDerivAt (R.traceW z) 0 (R.sigma z) := by
  simpa only [R.deriv_f hz, neg_neg, sub_self] using R.hasDerivAt_traceW z (R.abs_sigma_lt hz)

theorem hasDerivAt_deriv_traceW (z : ℝ) (hy : |y| < 1) :
    HasDerivAt (deriv (R.traceW z)) (-(ODE.denom R.U_star z y / ODE.c y ^ 5)) y := by
  refine ((ODE.hasDerivAt_Fx_x R.U_star z hy).const_sub (-deriv R.f z)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2] with x hx
  exact (R.hasDerivAt_traceW z (abs_lt.mpr hx)).deriv

theorem traceW_curvature (hz : z ∈ Icc (-R.D) R.p) :
    ∃ a ∈ Ioo 0 (R.sigma z), StrictConcaveOn ℝ (Icc 0 a) (R.traceW z) ∧
      StrictConvexOn ℝ (Ico a 1) (R.traceW z) := by
  obtain ⟨a, ha, _, hl, hr⟩ := R.exists_denom_sign_change hz
  have ha1 := ha.2.trans (R.state z hz).2
  have hc : ContinuousOn (R.traceW z) (Ico 0 1) := by
    intro x hx
    have hx' : |x| < 1 := lt_of_eq_of_lt (abs_of_nonneg hx.1) hx.2
    exact (R.hasDerivAt_traceW z hx').continuousAt.continuousWithinAt
  refine ⟨a, ha, ?_, ?_⟩
  · apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
      (hc.mono ((Icc_subset_Ico_iff ha.1.le).mpr ⟨le_rfl, ha1⟩))
    rw [interior_Icc]
    intro x hx
    have hx' : |x| < 1 := lt_of_eq_of_lt (abs_of_pos hx.1) (hx.2.trans ha1)
    change deriv (deriv (R.traceW z)) x < 0
    rw [(R.hasDerivAt_deriv_traceW z hx').deriv]
    exact neg_neg_of_pos (div_pos (hl x hx.2) (pow_pos (ODE.c_pos hx') _))
  · apply strictConvexOn_of_deriv2_pos (convex_Ico _ _) (hc.mono (Ico_subset_Ico ha.1.le le_rfl))
    rw [interior_Ico]
    intro x hx
    have hx' : |x| < 1 := lt_of_eq_of_lt (abs_of_pos (ha.1.trans hx.1)) hx.2
    change 0 < deriv (deriv (R.traceW z)) x
    rw [(R.hasDerivAt_deriv_traceW z hx').deriv]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (hr x hx) (pow_pos (ODE.c_pos hx') _))

end ODERootData

namespace UpperTraceCert

variable {R : ODERootData} (T : UpperTraceCert R) {z y : ℝ}
include T

theorem traceW_pos (hz : z ∈ Icc (-R.D) R.p) (hy : y ∈ Ico (0 : ℝ) 1)
    (hne : y ≠ R.sigma z) : 0 < R.traceW z y := by
  obtain ⟨a, ha, hl, hr⟩ := R.traceW_curvature hz
  have hs : R.sigma z ∈ Ico a 1 := ⟨ha.2.le, (R.state z hz).2⟩
  have hd := R.hasDerivAt_traceW_sigma hz
  have right {x : ℝ} (hx : x ∈ Ico a 1) (hne : x ≠ R.sigma z) : 0 < R.traceW z x := by
    rw [← R.traceW_sigma hz]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (slope_neg_iff_of_le h.le).mp (hr.slope_lt_of_hasDerivAt hx hs h hd)
    · exact (slope_pos_iff_of_le h.le).mp (hr.lt_slope_of_hasDerivAt hs hx h hd)
  rcases le_total a y with h | h
  · exact right ⟨h, hy.2⟩ hne
  · have h0 : 0 < R.traceW z 0 := by
      rw [R.traceW_zero]
      exact T.j_pos z hz
    have hpos := right ⟨le_rfl, ha.2.trans hs.2⟩ ha.2.ne
    exact (lt_min h0 hpos).trans_le (hl.concaveOn.min_le_of_mem_Icc
      (left_mem_Icc.mpr ha.1.le) (right_mem_Icc.mpr ha.1.le) ⟨hy.1, h⟩)

theorem traceW_nonneg (hz : z ∈ Icc (-R.D) R.p) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ R.traceW z y := by
  by_cases h : y = R.sigma z
  · exact (h ▸ R.traceW_sigma hz).ge
  · exact (T.traceW_pos hz hy h).le

theorem traceW_eq_zero_iff (hz : z ∈ Icc (-R.D) R.p) (hy : y ∈ Ico (0 : ℝ) 1) :
    R.traceW z y = 0 ↔ y = R.sigma z :=
  ⟨fun he => by_contra fun h => (T.traceW_pos hz hy h).ne' he, fun h => h ▸ R.traceW_sigma hz⟩

end UpperTraceCert

namespace ODERootData

variable (R : ODERootData) {z y : ℝ}

def combinedW (z y : ℝ) : ℝ := R.combinedF z - y * R.combinedFSlope z - ODE.F R.U_star z y

theorem combinedW_expansion (z : ℝ) (hy : |y| < 1) :
    R.combinedW z y = R.combinedJ z - y * R.combinedJSlope z +
      (1 - ODE.c y) / ODE.c y * (R.U_star * (y * cos z + ODE.c y * sin z) - 1) := by
  rw [combinedW, combinedF, combinedFSlope, ODE.F]
  field_simp [(ODE.c_pos hy).ne']
  ring

theorem combinedW_zero (z : ℝ) : R.combinedW z 0 = R.combinedJ z := by
  rw [R.combinedW_expansion z (by simp)]
  simp [ODE.c]

theorem combinedW_eq_traceW (hz : z ∈ Icc (-R.D) R.p) : R.combinedW z = R.traceW z := by
  funext x
  rw [combinedW, traceW, R.combinedF_eq_f hz, R.combinedFSlope_eq_slope hz,
    (R.hasDerivAt_f hz).deriv]

end ODERootData

namespace UpperTraceCert

variable {R : ODERootData} (T : UpperTraceCert R) {z y : ℝ}
include T

theorem combinedW_nonneg_trace (hz : z ∈ Icc (-R.D) R.p) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ R.combinedW z y := by
  rw [R.combinedW_eq_traceW hz]
  exact T.traceW_nonneg hz hy

theorem combinedW_eq_zero_iff_trace (hz : z ∈ Icc (-R.D) R.p) (hy : y ∈ Ico (0 : ℝ) 1) :
    R.combinedW z y = 0 ↔ y = R.sigma z := by
  rw [R.combinedW_eq_traceW hz]
  exact T.traceW_eq_zero_iff hz hy

theorem combinedW_nonneg_p (hy : y ∈ Ico (0 : ℝ) 1) : 0 ≤ R.combinedW R.p y :=
  T.combinedW_nonneg_trace R.p_mem hy

theorem sigma_p_mem : R.sigma R.p ∈ Ioo 0 R.s :=
  ⟨(R.state _ R.p_mem).1, by linarith [T.sigma_p.2, abs_le.mp R.box.2.2.2.1]⟩

end UpperTraceCert

end DelaunayDirect
