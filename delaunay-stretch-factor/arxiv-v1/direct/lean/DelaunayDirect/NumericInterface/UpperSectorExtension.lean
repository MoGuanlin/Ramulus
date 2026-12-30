module

public import DelaunayDirect.NumericInterface.UpperSectorPhase
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set Filter SectorSpan
open scoped Topology

theorem SectorSpan.deriv_R_eq {L : ℝ} (h : L ∈ Icc 0 0.684) :
    deriv SectorSpan.R L = L * R_0 L / H_0 L := by
  have hc := chi_pos h
  rw [(hasDerivAt_R h).deriv, R_0, H_0]
  field_simp [(X_pos h).ne', (Y_pos h).ne']
  ring

namespace ODERootData

variable (R : ODERootData)

theorem p_lt_D : R.p < R.D := R.phase_order.2.2.2.trans R.D_mem.1

def spanOfP : ℝ → ℝ := Function.invFunOn R.P (Icc 0 R.L_star)

def addedJ (z : ℝ) : ℝ :=
  SectorSpan.R (R.spanOfP z) * R.g (R.Q (R.spanOfP z))

def addedJSlope (z : ℝ) : ℝ :=
  -SectorSpan.R (R.spanOfP z) * R.gSlope (R.Q (R.spanOfP z))

def addedJSecondFactor (z L : ℝ) : ℝ :=
  R_0 L / (1 + R.phaseSlope z L) *
    (R.gSlope z / H_0 L + L * R.gSecond z * R.phaseSlope z L)

def addedJSecond (z : ℝ) : ℝ :=
  R.spanOfP z * R.addedJSecondFactor (R.Q (R.spanOfP z)) (R.spanOfP z)

end ODERootData

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {L z : ℝ}
include S H T

theorem spanOfP_P (hL : L ∈ Icc 0 R.L_star) : R.spanOfP (R.P L) = L :=
  (S.strictAntiOn_P H T).injOn.leftInvOn_invFunOn hL

theorem spanOfP_spec (hz : z ∈ Icc R.p R.D) :
    R.spanOfP z ∈ Icc 0 R.L_star ∧ R.P (R.spanOfP z) = z := by
  rw [← S.P_range H T] at hz
  exact Function.invFunOn_pos hz

theorem spanOfP_p : R.spanOfP R.p = R.L_star := by
  rw [← H.P_star T, S.spanOfP_P H T ⟨R.L_star_mem.1.le, le_rfl⟩]

theorem spanOfP_D : R.spanOfP R.D = 0 := by
  rw [← H.P_zero T, S.spanOfP_P H T ⟨le_rfl, R.L_star_mem.1.le⟩]

theorem hasDerivWithinAt_spanOfP (hz : z ∈ Icc R.p R.D) :
    HasDerivWithinAt R.spanOfP (derivWithin R.P (Icc 0 R.L_star) (R.spanOfP z))⁻¹
      (Icc R.p R.D) z := by
  rw [← S.P_range H T] at hz ⊢
  obtain ⟨L, hL, rfl⟩ := hz
  rw [S.spanOfP_P H T hL]
  exact hasDerivWithinAt_invFunOn_Icc (S.continuousOn_P H T) (S.strictAntiOn_P H T).injOn hL
    (S.hasDerivWithinAt_P H T hL).differentiableWithinAt.hasDerivWithinAt
    ((S.derivWithin_P_lt_neg_one H T hL).trans neg_one_lt_zero).ne

theorem addedJ_P (hL : L ∈ Icc 0 R.L_star) :
    R.addedJ (R.P L) = SectorSpan.R L * R.g (R.Q L) := by
  rw [ODERootData.addedJ, S.spanOfP_P H T hL]

theorem addedJSlope_P (hL : L ∈ Icc 0 R.L_star) :
    R.addedJSlope (R.P L) = -SectorSpan.R L * R.gSlope (R.Q L) := by
  rw [ODERootData.addedJSlope, S.spanOfP_P H T hL]

theorem addedJSecond_P (hL : L ∈ Icc 0 R.L_star) :
    R.addedJSecond (R.P L) = L * R.addedJSecondFactor (R.Q L) L := by
  rw [ODERootData.addedJSecond, S.spanOfP_P H T hL]

private theorem hasDerivWithinAt_comp_spanOfP {F : ℝ → ℝ} {d : ℝ} (hz : z ∈ Icc R.p R.D)
    (hF : HasDerivWithinAt F (d * derivWithin R.P (Icc 0 R.L_star) (R.spanOfP z))
      (Icc 0 R.L_star) (R.spanOfP z)) :
    HasDerivWithinAt (F ∘ R.spanOfP) d (Icc R.p R.D) z := by
  have hn := (S.derivWithin_P_lt_neg_one H T (S.spanOfP_spec H T hz).1).trans neg_one_lt_zero
  refine (hF.comp z (S.hasDerivWithinAt_spanOfP H T hz)
    (fun _ hx => (S.spanOfP_spec H T hx).1)).congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ hn.ne, mul_one]

theorem hasDerivWithinAt_addedJ (hz : z ∈ Icc R.p R.D) :
    HasDerivWithinAt R.addedJ (R.addedJSlope z) (Icc R.p R.D) z := by
  have hL := (S.spanOfP_spec H T hz).1
  have hQ := (S.hasDerivWithinAt_Q H T hL).differentiableWithinAt.hasDerivWithinAt
  have hg := (R.hasDerivAt_g (S.Q_mem_trace H T hL)).comp_hasDerivWithinAt _ hQ
  have hr := (hasDerivAt_R (R.span_subset_grid hL)).differentiableAt.hasDerivAt
  refine S.hasDerivWithinAt_comp_spanOfP H T (F := fun L => SectorSpan.R L * R.g (R.Q L))
    hz ((hr.hasDerivWithinAt.fun_mul hg).congr_deriv ?_)
  rw [Function.comp_apply, S.deriv_R_mul_g_Q H T hL, ODERootData.addedJSlope,
    S.derivWithin_P H T hL]
  ring

theorem hasDerivWithinAt_addedJSlope (hz : z ∈ Icc R.p R.D) :
    HasDerivWithinAt R.addedJSlope (R.addedJSecond z) (Icc R.p R.D) z := by
  have hL := (S.spanOfP_spec H T hz).1
  have hc := R.span_subset_grid hL
  have hQ := (S.hasDerivWithinAt_Q H T hL).differentiableWithinAt.hasDerivWithinAt
  have hg := (R.hasDerivAt_gSlope (S.Q_mem_trace H T hL)).comp_hasDerivWithinAt _ hQ
  have hr := (hasDerivAt_R hc).differentiableAt.hasDerivAt
  have hp : 0 < 1 + derivWithin R.Q (Icc 0 R.L_star) (R.spanOfP z) := by
    linarith only [(S.derivWithin_Q_bounds H T hL).1]
  refine S.hasDerivWithinAt_comp_spanOfP H T (F := fun L => -SectorSpan.R L * R.gSlope (R.Q L))
    hz ((hr.hasDerivWithinAt.fun_neg.fun_mul hg).congr_deriv ?_)
  rw [Function.comp_apply, deriv_R_eq hc, R_eq hc, ODERootData.addedJSecond,
    ODERootData.addedJSecondFactor, ← S.derivWithin_Q_eq_phaseSlope H T hL,
    S.derivWithin_P H T hL, ODERootData.gSecond]
  field_simp [(H_0_pos hc).ne']
  ring

theorem derivWithin_addedJ (hz : z ∈ Icc R.p R.D) :
    derivWithin R.addedJ (Icc R.p R.D) z = R.addedJSlope z :=
  (S.hasDerivWithinAt_addedJ H T hz).derivWithin (uniqueDiffOn_Icc R.p_lt_D z hz)

theorem continuousOn_addedJSlope : ContinuousOn R.addedJSlope (Icc R.p R.D) :=
  fun _ hz => (S.hasDerivWithinAt_addedJSlope H T hz).continuousWithinAt

theorem contDiffOn_addedJ : ContDiffOn ℝ 1 R.addedJ (Icc R.p R.D) := by
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc R.p_lt_D)).mpr ⟨?_, ?_⟩
  · exact fun _ hz => (S.hasDerivWithinAt_addedJ H T hz).differentiableWithinAt
  · exact (S.continuousOn_addedJSlope H T).congr (fun _ hz => S.derivWithin_addedJ H T hz)

theorem addedJ_p : R.addedJ R.p = R.j R.p := by
  rw [ODERootData.addedJ, S.spanOfP_p H T, H.Q_star T, R.j_p_eq_span]

theorem addedJSlope_p : R.addedJSlope R.p = R.jSlope R.p := by
  rw [ODERootData.addedJSlope, S.spanOfP_p H T, H.Q_star T, R.jSlope_p_eq_span]

theorem addedJ_D : R.addedJ R.D = 0 := by
  rw [ODERootData.addedJ, S.spanOfP_D H T, R_zero, zero_mul]

theorem addedJSlope_D : R.addedJSlope R.D = 0 := by
  rw [ODERootData.addedJSlope, S.spanOfP_D H T, R_zero, neg_zero, zero_mul]

theorem addedJSlope_neg (hz : z ∈ Ico R.p R.D) : R.addedJSlope z < 0 := by
  rw [← S.P_range_Ioc H T] at hz
  obtain ⟨L, hL, rfl⟩ := hz
  have hc := mem_Icc_of_Ioc hL
  rw [S.addedJSlope_P H T hc]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (R_pos ⟨hL.1, (R.span_subset_grid hc).2⟩))
    (T.gSlope_pos (S.Q_mem_trace H T hc))

theorem derivWithin_addedJ_neg (hz : z ∈ Ico R.p R.D) :
    derivWithin R.addedJ (Icc R.p R.D) z < 0 := by
  rw [S.derivWithin_addedJ H T (mem_Icc_of_Ico hz)]
  exact S.addedJSlope_neg H T hz

theorem strictAntiOn_addedJ : StrictAntiOn R.addedJ (Icc R.p R.D) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (S.contDiffOn_addedJ H T).continuousOn ?_
  intro z hz
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]
  rw [interior_Icc] at hz
  exact S.derivWithin_addedJ_neg H T ⟨hz.1.le, hz.2⟩

theorem addedJ_pos (hz : z ∈ Ico R.p R.D) : 0 < R.addedJ z := by
  rw [← S.addedJ_D H T]
  exact S.strictAntiOn_addedJ H T (mem_Icc_of_Ico hz) ⟨R.p_lt_D.le, le_rfl⟩ hz.2

end UpperSectorSpanCert

end DelaunayDirect
