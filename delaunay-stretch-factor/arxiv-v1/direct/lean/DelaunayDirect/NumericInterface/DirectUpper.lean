module

public import DelaunayDirect.NumericInterface.UpperWallSupport
public import DelaunayDirect.NumericInterface.UpperWallCapTaylorCover
public import DelaunayDirect.NumericInterface.UpperProfileAffineCells
public import DelaunayDirect.NumericInterface.UpperProfileCommonPhaseCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect

open Real Set WallCap

structure DirectUpperNumericCert (R : ODERootData) : Prop where
  trace : UpperTraceCert R
  sectorTrace : UpperSectorTraceCert R
  sectorSpan : UpperSectorSpanCert
  sectorCurvature : UpperSectorCurvatureCert R
  sectorSupport : UpperSectorSupportCert R
  wallSupport : UpperWallSupportCert R
  wallSpan : UpperWallSpanCert
  wallEndpoint : UpperWallEndpointCert R
  wallCapHessian : UpperWallCapHessianCert R
  wallCapTaylor : ∃ (B : ODE.TaylorGrid.ForwardData) (rows : TaylorPlan.selected.Rows),
    UpperWallCapTaylorCert R B ∧ UpperWallCapTaylorCoverCert R B TaylorPlan.selected rows
  profileDifferential : UpperProfileDifferentialCert R
  profileNegativeDifferential : UpperProfileNegativeDifferentialCert R
  profileSimpleCorners : UpperProfileSimpleCornersCert R
  profileAffineContact : UpperProfileAffineContactCert R
  profileAffineCells : UpperProfileAffineCellsCert R
  profileCommonPhase : UpperProfileCommonPhaseCert R

namespace DirectUpperNumericCert

variable {R : ODERootData} (C : DirectUpperNumericCert R) {z y r : ℝ}
include C

theorem hasDerivWithinAt_combinedF (hz : z ∈ Icc (-R.D) R.D) :
    HasDerivWithinAt R.combinedF (R.combinedFSlope z) (Icc (-R.D) R.D) z :=
  C.sectorSpan.hasDerivWithinAt_combinedF C.sectorTrace C.trace hz

theorem combinedJ_D : R.combinedJ R.D = 0 :=
  C.sectorSpan.combinedJ_D C.sectorTrace C.trace

theorem combinedJ_nonneg (hz : z ∈ Icc (-R.D) R.D) : 0 ≤ R.combinedJ z :=
  C.sectorSpan.combinedJ_nonneg C.sectorTrace C.trace hz

theorem combinedG_nonneg (hz : z ∈ Icc (-R.D) R.D) : 0 ≤ R.combinedG z :=
  C.sectorCurvature.combinedG_nonneg C.sectorSpan C.sectorTrace C.trace hz

theorem continuousOn_combinedRho : ContinuousOn R.combinedRho (Icc (-R.D) R.D) :=
  C.sectorSpan.continuousOn_combinedRho C.sectorTrace C.trace

theorem strictMonoOn_combinedRho : StrictMonoOn R.combinedRho (Icc (-R.D) R.D) :=
  C.sectorCurvature.strictMonoOn_combinedRho C.sectorSpan C.sectorTrace C.trace

theorem combinedRho_D : R.combinedRho R.D = 1 :=
  C.sectorSpan.combinedRho_D C.sectorTrace C.trace

theorem combinedRho_range : R.combinedRho '' Icc (-R.D) R.D = Icc R.profileD 1 := by
  rw [R.profileD_eq_combinedRho]
  exact C.sectorCurvature.combinedRho_range C.sectorSpan C.sectorTrace C.trace

theorem combinedRho_mem (hz : z ∈ Icc (-R.D) R.D) : R.combinedRho z ∈ Icc R.profileD 1 :=
  C.combinedRho_range ▸ mem_image_of_mem R.combinedRho hz

theorem combinedW_nonneg (hz : z ∈ Icc (-R.D) R.D) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ R.combinedW z y :=
  C.wallSupport.combinedW_nonneg C.sectorSupport C.sectorSpan C.sectorTrace C.trace hz hy

theorem wallCapCover :
    ∃ rows : TaylorPlan.selected.Rows, R.wallCapCover (TaylorPlan.selected.tree rows 0 1 0 1) := by
  obtain ⟨_, rows, forward, leaves⟩ := C.wallCapTaylor
  exact ⟨rows, leaves.wallCapCover forward⟩

variable {b e : ℝ}

theorem wall_comparison (he : 0 < e) (heb : e < b) (hb : b ≤ 1.1)
    (hcoord : b - sin b = e + sin e) (hz : z ∈ Icc (-R.D) (R.D - (b - e))) :
    sin e / sin b * R.combinedG (-z - (b - e)) ≤ R.combinedJ z := by
  obtain ⟨_, hc⟩ := C.wallCapCover
  exact C.wallCapHessian.wall_comparison hc C.wallEndpoint C.wallSpan C.sectorCurvature
    C.sectorSpan C.sectorTrace C.trace he heb hb hcoord hz

variable {a t p q δ : ℝ}

theorem profileChecks : UpperProfilePolynomialCert R ∧ UpperProfilePhasesAndKnotsCert R :=
  ⟨R.upperProfilePolynomialCert, C.trace.upperProfilePhasesAndKnotsCert⟩

theorem profileF_nonneg (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 R.profileD) :
    0 ≤ R.profileF a t :=
  C.profileDifferential.profileF_nonneg C.trace ha ht

theorem profileDifferential_phase (ha : a ∈ Icc 0 (π / 2)) (hz : z ∈ Icc (-R.D) R.D)
    (hr : r ≤ R.combinedRho z) :
    0 ≤ R.profileDifferential a r (R.combinedF z - r * R.U_star * sin z) 0
      (-R.U_star * sin z) := by
  have hU := R.one_lt_price_cos_combined hz
  have hp := (zero_lt_one.trans hU).le
  have hsqrt : √(R.U_star ^ 2 - (-R.U_star * sin z) ^ 2) = R.U_star * cos z := by
    rw [mul_pow, neg_sq, ← mul_one_sub, ← cos_sq', ← mul_pow, Real.sqrt_sq hp]
  rw [ODERootData.profileDifferential, hsqrt]
  rcases ha.2.eq_or_lt with rfl | h
  · simpa using (sub_nonneg.mpr hU.le)
  have hs : sin a ∈ Ico (0 : ℝ) 1 :=
    ⟨ProfileNegative.sin_nonneg ha,
      (sin_lt_sin_of_lt_of_le_pi_div_two
        ((neg_nonpos.mpr pi_div_two_pos.le).trans ha.1) le_rfl h).trans_eq sin_pi_div_two⟩
  have hc := ProfileNegative.cos_nonneg ha
  have hw := mul_nonneg hc (C.combinedW_nonneg hz hs)
  rw [R.cos_mul_combinedW ⟨ha.1, h⟩ hz] at hw
  have hclip := mul_nonneg (mul_nonneg (mul_nonneg hc hs.1) hp) (sub_nonneg.mpr hr)
  linarith only [hw, hclip]

theorem profileNegF_of_high_bounds (ha : a ∈ Icc 0 (π / 2)) (ht : t ∈ Icc R.profileD 1)
    (hp : |p| ≤ R.profileH) (hl : q ≤ R.profileLine t) (he : q - 1 ≤ R.profileH * (1 - t)) :
    0.010 < R.profileNegF a t p (q - t) :=
  C.profileNegativeDifferential.profileNegF_of_high_bounds ha ht hp hl he

open ProfileMatch

theorem profileNegLeft_D (hb : b ∈ Ioc 0 1.1) :
    k b * R.combinedG R.D < R.U_star * sin (L b + R.D) - R.profileH :=
  C.profileSimpleCorners.profileNegLeft_D C.sectorSpan C.sectorTrace C.trace hb

theorem profilePosLeft_D (hb : b ∈ Ioc 0 0.6) :
    k b * R.combinedG R.D ∈ Ioo 0 ((1 - R.profileD) * (R.U_star * sin (L b + R.D) - 1)) :=
  C.profileSimpleCorners.profilePosLeft_D C.sectorSpan C.sectorTrace C.trace hb

theorem exists_profileCornerLHS_neg (hb : b ∈ Ioc 0 R.profileEnd) (ht : 0 ≤ t)
    (hpoly : t ≤ R.profileD → q = R.profilePoly t)
    (hline : q ≤ R.profileLine t) (hslope : q ≤ 1.238 * t) :
    ∃ z ∈ Icc (-R.D) R.D, 1 + q ≤ R.profileCornerLHS b (-t) z := by
  have hk := (k_pos (R.profileMatch_subset hb)).le
  rcases le_total b 1.1 with h | h
  · have hD := right_mem_Icc.mpr (neg_lt_self R.D_mem.1).le
    refine ⟨R.D, hD, ?_⟩
    have hleft := C.profileNegLeft_D ⟨hb.1, h⟩
    have hgap := (mul_nonneg hk (C.combinedG_nonneg hD)).trans hleft.le
    rw [ODERootData.profileLine] at hline
    rw [ODERootData.profileCornerLHS]
    linarith only [hline, hleft, mul_nonneg ht hgap]
  rcases le_total b 1.4 with hm | hm
  · refine ⟨0, ⟨neg_nonpos.mpr R.D_mem.1.le, R.D_mem.1.le⟩, ?_⟩
    obtain ⟨h₁, h₀⟩ := C.profileSimpleCorners.profileNegMiddle ⟨h, hm⟩
    have hg := C.trace.combinedG_zero_lt C.sectorSpan C.sectorTrace
    rw [ODERootData.profileCornerLHS, add_zero]
    linarith only [h₀, hslope, mul_le_mul_of_nonneg_right h₁.le ht,
      mul_le_mul_of_nonneg_left hg.le hk]
  have hright : b ∈ Icc 1.4 R.profileEnd := ⟨hm, hb.2⟩
  exact ⟨_, R.trace_subset_combined (mem_Icc_of_Ico
    (R.profileAffineZ_mem (R.profileAffineOffset_mem hright))),
    C.profileAffineCells.profileCornerLHS_affine C.profileAffineContact hright ht hpoly
      (fun _ => hline)⟩

theorem profileCornerLHS_pos_left (hb : b ∈ Ioc 0 0.6) (ht : t ≤ R.profileD) (hq : t ≤ q) :
    1 - q < R.profileCornerLHS b t R.D := by
  obtain ⟨hl, hu⟩ := C.profilePosLeft_D hb
  have hp := pos_of_mul_pos_right (hl.trans hu) (sub_nonneg.mpr R.profileD_lt_one.le)
  have hm := mul_nonneg (sub_nonneg.mpr ht) hp.le
  rw [ODERootData.profileCornerLHS]
  linarith only [hu, hm, hq]

theorem profileCornerLHS_pos_middle (hb : b ∈ Icc 1.1 (π / 2)) (ht : t ≤ 1) (hq : 1 ≤ q) :
    1 - q ≤ R.profileCornerLHS b t (-R.D) := by
  have hs := sin_b_pos (C.profileSimpleCorners.profilePosMiddle hb)
  rw [ODERootData.profileCornerLHS, R.combinedG_initial, mul_zero, sub_zero, ← sub_eq_add_neg]
  exact (sub_nonpos.mpr hq).trans
    (mul_nonneg (mul_nonneg R.price_pos.le (sub_nonneg.mpr ht)) hs.le)

theorem profileCornerLHS_pos_right (hb : b ∈ Icc (π / 2) R.profileEnd) (ht : t ≤ 1)
    (hq : 0.33 * (1 - t) ≤ q - t) :
    0.14 * (1 - t) ≤ R.profileCornerLHS b t (-R.D) - (1 - ProfilePositive.value true b t q) := by
  have hs := sin_b_pos (R.profileMatch_subset ⟨pi_div_two_pos.trans_le hb.1, hb.2⟩)
  have hm := mul_le_mul_of_nonneg_left hq (pow_nonneg hs.le 5)
  have hr := mul_le_mul_of_nonneg_right (C.profileSimpleCorners.profilePosRight hb).2.le
    (sub_nonneg.mpr ht)
  rw [← R.profilePosResidual_eq_corner, ODERootData.profilePosResidual, R.combinedG_initial,
    mul_zero, sub_zero, ← sub_eq_add_neg, ProfilePositive.weight, ite_eq_left rfl]
  linarith only [hr, hm]

theorem profileCornerLHS_table1 (hb : b ∈ Icc 0.6 1.1) (ht : t ∈ Icc 0 R.profileD) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) - (1 - R.profilePoly t) :=
  C.profileCommonPhase.profileCornerLHS_table1 C.sectorSpan C.sectorTrace C.trace hb ht

theorem profileCornerLHS_table2 {Q : ℝ → ℝ} (hQ : ConcaveOn ℝ (Icc 0 (R.rho R.p)) Q)
    (hk : ∀ j, Q (R.profileKnot j) = R.profileKnotValue j)
    (hb : b ∈ Icc 1.1 (π / 2)) (ht : t ∈ Icc 0 (R.rho R.p)) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) - (1 - Q t) :=
  C.profileCommonPhase.profileCornerLHS_table2 C.sectorSpan C.sectorTrace C.trace hQ hk hb ht

theorem profileCornerLHS_table3 (hb : b ∈ Icc (π / 2) R.profileEnd) (ht : t ∈ Icc 0 R.profileD) :
    ∃ i : Fin 129, 0.0001 < R.profileCornerLHS b t (R.profilePhase i) -
      (1 - ProfilePositive.value true b t (R.profilePoly t)) :=
  C.profileCommonPhase.profileCornerLHS_table3 C.sectorSpan C.sectorTrace C.trace hb ht

end DirectUpperNumericCert

end DelaunayDirect
