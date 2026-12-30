module

public import DelaunayDirect.NumericInterface.DirectUpper
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData)

def phaseCost (r z : ℝ) : ℝ := R.combinedF z - r * R.U_star * sin z

def hPhase (r : ℝ) : ℝ :=
  Function.invFunOn R.combinedRho (Icc (-R.D) R.D) (max R.profileD r)

def h (r : ℝ) : ℝ := R.phaseCost r (R.hPhase r)

theorem phaseCost_eq_j (r z : ℝ) :
    R.phaseCost r z = 1 + R.combinedJ z + (1 - r) * R.U_star * sin z := by
  unfold phaseCost combinedF
  ring

theorem one_add_phaseCost_eq_g (r z : ℝ) :
    1 + R.phaseCost r z = R.combinedG z - (1 + r) * R.U_star * sin z := by
  unfold phaseCost combinedF combinedG
  ring

theorem phaseCost_neg_D (r : ℝ) : R.phaseCost r (-R.D) = R.profileLine r :=
  (R.profileLine_eq_initial r).symm

theorem profileD_subset_positions : Icc R.profileD 1 ⊆ Icc (-1 : ℝ) 1 :=
  Icc_subset_Icc (neg_one_lt_zero.trans R.profileD_pos).le le_rfl

end ODERootData

namespace DirectUpperNumericCert

open ODERootData

variable {R : ODERootData} (C : DirectUpperNumericCert R) {r z : ℝ}
include C

private theorem clipped_mem_image (hr : r ∈ Icc (-1 : ℝ) 1) :
    max R.profileD r ∈ R.combinedRho '' Icc (-R.D) R.D := by
  rw [C.combinedRho_range]
  exact ⟨le_max_left _ _, max_le R.profileD_lt_one.le hr.2⟩

theorem hPhase_spec (hr : r ∈ Icc (-1 : ℝ) 1) :
    R.hPhase r ∈ Icc (-R.D) R.D ∧ R.combinedRho (R.hPhase r) = max R.profileD r :=
  Function.invFunOn_pos (C.clipped_mem_image hr)

theorem hPhase_mem (hr : r ∈ Icc (-1 : ℝ) 1) : R.hPhase r ∈ Icc (-R.D) R.D :=
  (C.hPhase_spec hr).1

theorem le_combinedRho_hPhase (hr : r ∈ Icc (-1 : ℝ) 1) :
    r ≤ R.combinedRho (R.hPhase r) :=
  (le_max_right _ _).trans_eq (C.hPhase_spec hr).2.symm

theorem combinedRho_hPhase (hr : r ∈ Icc R.profileD 1) : R.combinedRho (R.hPhase r) = r :=
  (C.hPhase_spec (R.profileD_subset_positions hr)).2.trans (max_eq_right hr.1)

theorem hPhase_combinedRho (hz : z ∈ Icc (-R.D) R.D) : R.hPhase (R.combinedRho z) = z := by
  rw [hPhase, max_eq_right (C.combinedRho_mem hz).1]
  exact C.strictMonoOn_combinedRho.injOn.leftInvOn_invFunOn hz

theorem hPhase_of_le (hr : r ≤ R.profileD) : R.hPhase r = -R.D := by
  rw [hPhase, max_eq_left hr, R.profileD_eq_combinedRho]
  exact C.strictMonoOn_combinedRho.injOn.leftInvOn_invFunOn
    (left_mem_Icc.mpr (neg_lt_self R.D_mem.1).le)

theorem hPhase_one : R.hPhase 1 = R.D := by
  rw [← C.combinedRho_D]
  exact C.hPhase_combinedRho (right_mem_Icc.mpr (neg_lt_self R.D_mem.1).le)

theorem hPhase_le_iff (hr : r ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-R.D) R.D) :
    R.hPhase r ≤ z ↔ r ≤ R.combinedRho z := by
  rw [← C.strictMonoOn_combinedRho.le_iff_le (C.hPhase_mem hr) hz, (C.hPhase_spec hr).2,
    max_le_iff, and_iff_right (C.combinedRho_mem hz).1]

theorem strictMonoOn_hPhase : StrictMonoOn R.hPhase (Icc R.profileD 1) := by
  intro x hx y hy hxy
  rw [← C.strictMonoOn_combinedRho.lt_iff_lt (C.hPhase_mem (R.profileD_subset_positions hx))
    (C.hPhase_mem (R.profileD_subset_positions hy)), C.combinedRho_hPhase hx, C.combinedRho_hPhase hy]
  exact hxy

theorem continuousOn_hPhase : ContinuousOn R.hPhase (Icc (-1 : ℝ) 1) := by
  have hc : ContinuousOn (fun r => max R.profileD r) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.sup continuousOn_id
  exact (SectorSpan.continuousOn_invFunOn_Icc C.continuousOn_combinedRho
    C.strictMonoOn_combinedRho.injOn).comp hc (fun _ hr => C.clipped_mem_image hr)

theorem hasDerivWithinAt_phaseCost (r : ℝ) (hz : z ∈ Icc (-R.D) R.D) :
    HasDerivWithinAt (R.phaseCost r) (R.U_star * cos z * (R.combinedRho z - r))
      (Icc (-R.D) R.D) z := by
  refine ((C.hasDerivWithinAt_combinedF hz).fun_sub
    ((hasDerivAt_sin z).const_mul (r * R.U_star)).hasDerivWithinAt).congr_deriv ?_
  rw [← R.combinedRho_mul_price_cos hz]
  ring

theorem continuousOn_phaseCost (r : ℝ) : ContinuousOn (R.phaseCost r) (Icc (-R.D) R.D) :=
  fun _ hz => (C.hasDerivWithinAt_phaseCost r hz).continuousWithinAt

theorem strictAntiOn_phaseCost (hr : r ∈ Icc (-1 : ℝ) 1) :
    StrictAntiOn (R.phaseCost r) (Icc (-R.D) (R.hPhase r)) := by
  have hs := Icc_subset_Icc (le_refl (-R.D)) (C.hPhase_mem hr).2
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := fun z => R.U_star * cos z * (R.combinedRho z - r))
    ((C.continuousOn_phaseCost r).mono hs)
    (fun z hz => (C.hasDerivWithinAt_phaseCost r (hs (interior_subset hz))).mono
      (interior_subset.trans hs)) ?_
  rw [interior_Icc]
  intro z hz
  have hm := hs (Ioo_subset_Icc_self hz)
  have hlt : R.combinedRho z < r := lt_of_not_ge fun h =>
    hz.2.not_ge ((C.hPhase_le_iff hr hm).mpr h)
  exact mul_neg_of_pos_of_neg (zero_lt_one.trans (R.one_lt_price_cos_combined hm)) (sub_neg.mpr hlt)

theorem strictMonoOn_phaseCost (hr : r ∈ Icc (-1 : ℝ) 1) :
    StrictMonoOn (R.phaseCost r) (Icc (R.hPhase r) R.D) := by
  have hp := C.hPhase_mem hr
  have hs := Icc_subset_Icc hp.1 (le_refl R.D)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := fun z => R.U_star * cos z * (R.combinedRho z - r))
    ((C.continuousOn_phaseCost r).mono hs)
    (fun z hz => (C.hasDerivWithinAt_phaseCost r (hs (interior_subset hz))).mono
      (interior_subset.trans hs)) ?_
  rw [interior_Icc]
  intro z hz
  have hm := hs (Ioo_subset_Icc_self hz)
  have hlt := (C.le_combinedRho_hPhase hr).trans_lt (C.strictMonoOn_combinedRho hp hm hz.1)
  exact mul_pos (zero_lt_one.trans (R.one_lt_price_cos_combined hm)) (sub_pos.mpr hlt)

theorem h_lt_phaseCost (hr : r ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-R.D) R.D)
    (hne : z ≠ R.hPhase r) : R.h r < R.phaseCost r z := by
  have hp := C.hPhase_mem hr
  rcases lt_or_gt_of_ne hne with h | h
  · exact C.strictAntiOn_phaseCost hr ⟨hz.1, h.le⟩ ⟨hp.1, le_rfl⟩ h
  · exact C.strictMonoOn_phaseCost hr ⟨le_rfl, hp.2⟩ ⟨h.le, hz.2⟩ h

theorem h_le_phaseCost (hr : r ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-R.D) R.D) :
    R.h r ≤ R.phaseCost r z := by
  rcases eq_or_ne z (R.hPhase r) with rfl | h
  · exact le_rfl
  · exact (C.h_lt_phaseCost hr hz h).le

theorem h_le_profileLine (hr : r ∈ Icc (-1 : ℝ) 1) : R.h r ≤ R.profileLine r := by
  rw [← R.phaseCost_neg_D]
  exact C.h_le_phaseCost hr (left_mem_Icc.mpr (neg_lt_self R.D_mem.1).le)

theorem h_eq_profileLine_of_le (hr : r ≤ R.profileD) : R.h r = R.profileLine r := by
  rw [h, C.hPhase_of_le hr, R.phaseCost_neg_D]

theorem h_one : R.h 1 = 1 := by
  rw [h, C.hPhase_one, R.phaseCost_eq_j, C.combinedJ_D]
  ring

theorem h_combinedRho (hz : z ∈ Icc (-R.D) R.D) :
    R.h (R.combinedRho z) = R.combinedF z - R.combinedRho z * R.U_star * sin z := by
  rw [h, C.hPhase_combinedRho hz, phaseCost]

theorem h_rho (hz : z ∈ Icc (-R.D) R.p) :
    R.h (R.rho z) = R.f z - R.rho z * R.U_star * sin z := by
  rw [← R.combinedRho_eq_rho hz, C.h_combinedRho (R.trace_subset_combined hz), R.combinedF_eq_f hz]

theorem one_lt_h_rho_p : 1 < R.h (R.rho R.p) := by
  rw [C.h_rho R.p_mem]
  exact C.profileChecks.2.value_gt

theorem h_profileKnot {j : Fin 65} (hj : 32 ≤ j) :
    R.h (R.profileKnot j) = R.profileKnotValue j := by
  rw [R.profileKnotValue_trace hj, R.profileKnot_trace hj, C.h_rho (R.profileKnotPhase_mem j)]

theorem concaveOn_h : ConcaveOn ℝ (Icc (-1 : ℝ) 1) R.h := by
  have hc : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := C.hPhase_mem (hc hx hy ha hb hab)
  refine (add_le_add (mul_le_mul_of_nonneg_left (C.h_le_phaseCost hx hz) ha)
    (mul_le_mul_of_nonneg_left (C.h_le_phaseCost hy hz) hb)).trans_eq ?_
  simp only [smul_eq_mul, h, phaseCost, eq_sub_of_add_eq hab]
  ring

end DirectUpperNumericCert

end DelaunayDirect
