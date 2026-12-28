module

public import DelaunayDirect.NumericInterface.UpperSectorSupportCells
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set SectorSupport

namespace ODERootData

variable (R : ODERootData) {y : ℝ}

theorem combinedW_pos_iff_quartic (z : ℝ) (hy : y ∈ Icc 0 R.s) :
    0 < R.combinedW z y ↔ 0 < quartic (R.supportCoeffs z) (halfTan y) := by
  have hu := R.halfTan_mem hy
  rw [R.supportQuartic_eq z hu, mul_pos_iff_of_pos_left (scale_pos hu),
    stateOfTan_halfTan (Icc_subset_Ico_right R.control_order.2.2 hy)]

theorem hasDerivAt_combinedW (z : ℝ) (hy : |y| < 1) :
    HasDerivAt (R.combinedW z) (-R.combinedFSlope z - ODE.Fx R.U_star z y) y := by
  have h := ((hasDerivAt_id' y).mul_const (R.combinedFSlope z)).const_sub (R.combinedF z)
  exact (h.fun_sub (ODE.hasDerivAt_F_x R.U_star z hy)).congr_deriv (by rw [one_mul])

end ODERootData

namespace UpperSectorSupportCert

variable {R : ODERootData} (C : UpperSectorSupportCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {z u y : ℝ}
include C S H T

theorem strictMonoOn_supportQuartic_last (hu : u ∈ Icc (0.305 : ℝ) (3 / 8)) :
    StrictMonoOn (fun z => quartic (R.supportCoeffs z) u) (Icc R.p (R.supportPhase 16256)) := by
  have hsub : Icc R.p (R.supportPhase 16256) ⊆ Icc R.p R.D :=
    Icc_subset_Icc le_rfl (S.supportPhase_cut_mem H T).2.le
  have hd (x : ℝ) (hx : x ∈ Icc R.p (R.supportPhase 16256)) :=
    (S.hasDerivWithinAt_supportQuartic H T (hsub hx) u).mono hsub
  exact strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => quartic (R.supportSlopeCoeffs x) u)
    (convex_Icc _ _) (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun _ hx => (C.supportQuartics_pos_last S H T (interior_subset hx)).2 u hu)

theorem supportQuartic_pos_last (hz : z ∈ Ioc R.p (R.supportPhase 16256))
    (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : 0 < quartic (R.supportCoeffs z) u := by
  have hc := mem_Icc_of_Ioc hz
  rcases le_total u 0.305 with h | h
  · exact (C.supportQuartics_pos_last S H T hc).1 u ⟨hu.1, h⟩
  · have hp := left_mem_Icc.mpr (hc.1.trans hc.2)
    exact (T.supportQuartic_nonneg_p hu).trans_lt
      (C.strictMonoOn_supportQuartic_last S H T ⟨h, hu.2⟩ hp hc hz.1)

theorem supportQuartic_nonneg_last (hz : z ∈ Icc R.p (R.supportPhase 16256))
    (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : 0 ≤ quartic (R.supportCoeffs z) u := by
  rcases hz.1.eq_or_lt with h | h
  · rw [← h]
    exact T.supportQuartic_nonneg_p hu
  · exact (C.supportQuartic_pos_last S H T ⟨h, hz.2⟩ hu).le

theorem supportQuartic_pos_full (hz : z ∈ Ico (R.supportPhase 16256) R.D)
    (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : 0 < quartic (R.supportCoeffs z) u := by
  have hc := mem_Icc_of_Ico hz
  rw [← S.supportPhase_zero H T] at hc
  obtain ⟨i, hi, Li, hli, hqi, L, hL, rfl, hs⟩ :=
    S.exists_supportPhase_cell H T (by decide) (by decide) hc
  rcases C.supportQuartic_pos_or_bracket_full_cell S H T hi.2 hli hqi hL hs hu with hp | hb
  · exact hp
  · have h := R.added_subset_combined (S.P_mem H T hL)
    rw [R.supportQuartic_eq _ hu]
    exact mul_pos (scale_pos hu) ((S.combinedJ_pos H T ⟨h.1, hz.2⟩).trans_le
      (S.combinedJ_le_combinedW_of_bracket H T h hb (stateOfTan_mem hu)))

theorem supportQuartic_nonneg_added (hz : z ∈ Icc R.p R.D)
    (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : 0 ≤ quartic (R.supportCoeffs z) u := by
  rcases le_total z (R.supportPhase 16256) with h | h
  · exact C.supportQuartic_nonneg_last S H T ⟨hz.1, h⟩ hu
  · exact C.supportQuartic_nonneg_full S H T ⟨h, hz.2⟩ hu

theorem supportQuartic_pos_added (hz : z ∈ Ioo R.p R.D)
    (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : 0 < quartic (R.supportCoeffs z) u := by
  rcases le_total z (R.supportPhase 16256) with h | h
  · exact C.supportQuartic_pos_last S H T ⟨hz.1, h⟩ hu
  · exact C.supportQuartic_pos_full S H T ⟨h, hz.2⟩ hu

theorem combinedW_nonneg_added (hz : z ∈ Icc R.p R.D) (hy : y ∈ Icc 0 R.s) :
    0 ≤ R.combinedW z y :=
  (R.combinedW_nonneg_iff_quartic z hy).mpr
    (C.supportQuartic_nonneg_added S H T hz (R.halfTan_mem hy))

theorem combinedW_pos_added (hz : z ∈ Ioo R.p R.D) (hy : y ∈ Icc 0 R.s) :
    0 < R.combinedW z y :=
  (R.combinedW_pos_iff_quartic z hy).mpr
    (C.supportQuartic_pos_added S H T hz (R.halfTan_mem hy))

theorem combinedW_eq_zero_iff_added (hz : z ∈ Icc R.p R.D) (hy : y ∈ Icc 0 R.s) :
    R.combinedW z y = 0 ↔ (z = R.p ∧ y = R.sigma R.p) ∨ (z = R.D ∧ y = 0) := by
  have hy' := Icc_subset_Ico_right R.control_order.2.2 hy
  rcases hz.1.eq_or_lt with h | h
  · rw [← h, T.combinedW_eq_zero_iff_trace R.p_mem hy']
    simp [R.p_lt_D.ne]
  rcases hz.2.eq_or_lt with h' | h'
  · rw [h', S.combinedW_D_eq_zero_iff H T hy']
    simp [R.p_lt_D.ne']
  · simp [h.ne', h'.ne, (C.combinedW_pos_added S H T ⟨h, h'⟩ hy).ne']

end UpperSectorSupportCert

end DelaunayDirect
