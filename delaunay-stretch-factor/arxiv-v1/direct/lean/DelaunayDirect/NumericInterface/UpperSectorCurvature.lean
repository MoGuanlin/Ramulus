module

public import DelaunayDirect.NumericInterface.UpperSectorCombined
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set SectorSpan

structure UpperSectorCurvatureCert (R : ODERootData) : Prop where
  jSecondFactor_gt : ∀ w ∈ Icc (-R.D) R.q, ∀ L ∈ Icc 0 R.L_star, R.alpha w = mu L →
    2 * L * R_0 L * R.gSlope w < R.addedJSecondFactor w L
  g_test : ∀ w ∈ Icc (-R.D) R.q, ∀ L ∈ Icc 0 R.L_star, R.alpha w = mu L →
    let z := -w - L
    let gp := 2 * R.U_star * cos z - L ^ 2 * R_0 L * R.gSlope w
    0 < gp ∧ L * R.addedJSecondFactor w L - 2 * R.U_star * sin z < 2 * gp

theorem ODERootData.combinedG_initial (R : ODERootData) : R.combinedG (-R.D) = 0 :=
  (R.combinedG_eq_g ⟨le_rfl, R.p_mem.1⟩).trans R.g_initial

namespace UpperSectorCurvatureCert

variable {R : ODERootData} (C : UpperSectorCurvatureCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {z : ℝ}
include C S H T

theorem addedJSecond_gt (hz : z ∈ Ico R.p R.D) :
    2 * (-R.addedJSlope z) < R.addedJSecond z := by
  rw [← S.P_range_Ioc H T] at hz
  obtain ⟨L, hL, rfl⟩ := hz
  have hc := mem_Icc_of_Ioc hL
  obtain ⟨hw, he⟩ := S.Q_spec H T hc
  rw [S.addedJSlope_P H T hc, S.addedJSecond_P H T hc, R_eq (R.span_subset_grid hc)]
  calc
    _ = L * (2 * L * R_0 L * R.gSlope (R.Q L)) := by ring
    _ < _ := mul_lt_mul_of_pos_left (C.jSecondFactor_gt _ hw L hc he) hL.1

theorem combinedG_added_bounds (hz : z ∈ Icc R.p R.D) :
    0 < R.combinedGSlope z ∧
      R.addedJSecond z - 2 * R.U_star * sin z < 2 * R.combinedGSlope z := by
  rw [← S.P_range H T] at hz
  obtain ⟨L, hL, rfl⟩ := hz
  obtain ⟨hw, he⟩ := S.Q_spec H T hL
  rw [S.combinedGSlope_added H T (S.P_mem H T hL), S.addedJSlope_P H T hL,
    S.addedJSecond_P H T hL, R_eq (R.span_subset_grid hL), neg_mul, ← sub_eq_add_neg]
  exact C.g_test _ hw L hL he

theorem combinedGSlope_pos (hz : z ∈ Icc (-R.D) R.D) : 0 < R.combinedGSlope z := by
  rcases le_total z R.p with h | h
  · rw [R.combinedGSlope_eq_gSlope ⟨hz.1, h⟩]
    exact T.gSlope_pos ⟨hz.1, h⟩
  · exact (C.combinedG_added_bounds S H T ⟨h, hz.2⟩).1

theorem strictMonoOn_combinedG : StrictMonoOn R.combinedG (Icc (-R.D) R.D) :=
  strictMonoOn_of_hasDerivWithinAt_pos (f' := R.combinedGSlope) (convex_Icc _ _)
    (S.contDiffOn_combinedG H T).continuousOn
    (fun _ hz => (S.hasDerivWithinAt_combinedG H T (interior_subset hz)).mono interior_subset)
    (fun _ hz => C.combinedGSlope_pos S H T (interior_subset hz))

theorem combinedG_nonneg (hz : z ∈ Icc (-R.D) R.D) : 0 ≤ R.combinedG z := by
  rw [← R.combinedG_initial]
  exact (C.strictMonoOn_combinedG S H T).monotoneOn ⟨le_rfl, hz.1.trans hz.2⟩ hz hz.1

end UpperSectorCurvatureCert

theorem ODERootData.tan_lt_one_combined (R : ODERootData) {z : ℝ}
    (hz : z ∈ Icc (-R.D) R.D) : tan z < 1 := by
  have hD : R.D < π / 2 := by linarith [R.D_mem.2, two_le_pi]
  have h := Icc_subset_Ioo (neg_lt_neg hD) hD
  exact (strictMonoOn_tan.monotoneOn (h hz) (h ⟨hz.1.trans hz.2, le_rfl⟩) hz.2).trans_lt
    R.tan_D_lt_one

theorem UpperTraceCert.derivWithin_combinedRho_trace_pos {R : ODERootData}
    (T : UpperTraceCert R) {z : ℝ} (hz : z ∈ Icc (-R.D) R.p) :
    0 < derivWithin R.combinedRho (Icc (-R.D) R.p) z := by
  have hu := uniqueDiffOn_Icc (R.phase_order.1.trans R.phase_order.2.1) z hz
  rw [derivWithin_congr (fun _ hx => R.combinedRho_eq_rho hx) (R.combinedRho_eq_rho hz),
    (R.hasDerivAt_rho hz).differentiableAt.derivWithin hu]
  exact T.deriv_rho_pos hz

namespace UpperSectorCurvatureCert

variable {R : ODERootData} (C : UpperSectorCurvatureCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {z : ℝ}
include C S H T

theorem derivWithin_combinedRho_added_pos (hz : z ∈ Ico R.p R.D) :
    0 < derivWithin R.combinedRho (Icc R.p R.D) z := by
  have hc := mem_Icc_of_Ico hz
  have h := R.added_subset_combined hc
  rw [(S.hasDerivWithinAt_combinedRho_added H T hc).derivWithin (uniqueDiffOn_Icc R.p_lt_D z hc)]
  refine div_pos ?_ (zero_lt_one.trans (R.one_lt_price_cos_combined h))
  have hn := S.addedJSlope_neg H T hz
  have ht := mul_lt_mul_of_neg_left (R.tan_lt_one_combined h) hn
  linarith only [C.addedJSecond_gt S H T hz, hn, ht]

theorem deriv_combinedRho_pos (hz : z ∈ Ioo (-R.D) R.D) (hne : z ≠ R.p) :
    0 < deriv R.combinedRho z := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 h)]
    exact T.derivWithin_combinedRho_trace_pos ⟨hz.1.le, h.le⟩
  · rw [← derivWithin_of_mem_nhds (Icc_mem_nhds h hz.2)]
    exact C.derivWithin_combinedRho_added_pos S H T ⟨h.le, hz.2⟩

theorem strictMonoOn_combinedRho : StrictMonoOn R.combinedRho (Icc (-R.D) R.D) := by
  have left : StrictMonoOn R.combinedRho (Icc (-R.D) R.p) := by
    intro x hx y hy hxy
    rw [R.combinedRho_eq_rho hx, R.combinedRho_eq_rho hy]
    exact T.strictMonoOn_rho hx hy hxy
  have right : StrictMonoOn R.combinedRho (Icc R.p R.D) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((S.continuousOn_combinedRho H T).mono R.added_subset_combined) ?_
    intro z hz
    rw [interior_Icc] at hz
    exact C.deriv_combinedRho_pos S H T ⟨R.p_mem.1.trans_lt hz.1, hz.2⟩ hz.1.ne'
  rw [← Icc_union_Icc_eq_Icc R.p_mem.1 R.p_lt_D.le]
  exact left.union right (isGreatest_Icc R.p_mem.1) (isLeast_Icc R.p_lt_D.le)

theorem combinedRho_range :
    R.combinedRho '' Icc (-R.D) R.D = Icc (R.combinedRho (-R.D)) 1 := by
  rw [(S.continuousOn_combinedRho H T).image_Icc_of_monotoneOn (neg_lt_self R.D_mem.1).le
    (C.strictMonoOn_combinedRho S H T).monotoneOn, S.combinedRho_D H T]

end UpperSectorCurvatureCert

end DelaunayDirect
