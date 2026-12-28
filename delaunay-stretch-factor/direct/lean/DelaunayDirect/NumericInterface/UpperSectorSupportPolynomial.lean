module

public import DelaunayDirect.NumericInterface.UpperTraceSupport
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace SectorSupport

variable {y u : ℝ}

theorem one_le_add_c (hy : y ∈ Ico (0 : ℝ) 1) : 1 ≤ y + ODE.c y := by
  have ha : |y| < 1 := (abs_of_nonneg hy.1).trans_lt hy.2
  have hc := ODE.c_pos ha
  rw [← one_le_sq_iff₀ (add_nonneg hy.1 hc.le)]
  nlinarith only [ODE.c_sq ha, mul_nonneg hy.1 hc.le]

def halfTan (y : ℝ) : ℝ := tan (arcsin y / 2)

def stateOfTan (u : ℝ) : ℝ := 2 * u / (1 + u ^ 2)

theorem stateOfTan_halfTan (hy : y ∈ Ico (0 : ℝ) 1) : stateOfTan (halfTan y) = y := by
  rw [stateOfTan, halfTan, ← sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
  exact sin_arcsin (neg_one_lt_zero.le.trans hy.1) hy.2.le

theorem grid_lt_one (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : u < 1 :=
  hu.2.trans_lt (by norm_num)

theorem scale_pos (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : 0 < 1 - u ^ 4 :=
  sub_pos.mpr (pow_lt_one₀ hu.1 (grid_lt_one hu) (by decide))

theorem stateOfTan_mem (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : stateOfTan u ∈ Ico (0 : ℝ) 1 := by
  have hd := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)
  refine ⟨div_nonneg (mul_nonneg (by norm_num) hu.1) hd.le, (div_lt_one hd).mpr ?_⟩
  linarith only [sq_pos_of_pos (sub_pos.mpr (grid_lt_one hu))]

theorem c_stateOfTan (hu : u ∈ Icc (0 : ℝ) (3 / 8)) :
    ODE.c (stateOfTan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  have hy := stateOfTan_mem hu
  have ha : |stateOfTan u| < 1 := (abs_of_nonneg hy.1).trans_lt hy.2
  have hn := sub_pos.mpr ((sq_lt_one_iff₀ hu.1).mpr (grid_lt_one hu))
  have hd := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)
  rw [← sq_eq_sq₀ (ODE.c_pos ha).le (div_pos hn hd).le, ODE.c_sq ha, stateOfTan]
  field_simp
  ring

end SectorSupport

open SectorSupport

namespace ODERootData

variable (R : ODERootData) {y z : ℝ}

theorem halfTan_mem (hy : y ∈ Icc 0 R.s) : halfTan y ∈ Icc (0 : ℝ) (3 / 8) := by
  have h0 := div_nonneg (arcsin_nonneg.mpr hy.1) (by norm_num : (0 : ℝ) ≤ 2)
  have hle : arcsin y / 2 ≤ R.A_0 / 2 := div_le_div_of_nonneg_right
    (arcsin_le_arcsin hy.2) (by norm_num)
  have hA : R.A_0 / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [R.A_0_mem.1, pi_pos], by linarith [R.A_0_mem.2, pi_pos]⟩
  have hy' := hle.trans_lt hA.2
  refine ⟨tan_nonneg_of_nonneg_of_le_pi_div_two h0 hy'.le, ?_⟩
  exact (strictMonoOn_tan.monotoneOn ⟨(neg_neg_of_pos pi_div_two_pos).trans_le h0, hy'⟩
    hA hle).trans R.tan_half_A_0_lt.le

theorem supportBracket_pos (hz : z ∈ Icc (-R.D) R.D) (hs : 1 < R.U_star * sin z)
    (hy : y ∈ Ico (0 : ℝ) 1) : 0 < R.U_star * (y * cos z + ODE.c y * sin z) - 1 := by
  have hc := ODE.c_pos ((abs_of_nonneg hy.1).trans_lt hy.2)
  have hcos := mul_le_mul_of_nonneg_left (R.one_lt_price_cos_combined hz).le hy.1
  have hsin := mul_lt_mul_of_pos_left hs hc
  linarith only [one_le_add_c hy, hcos, hsin]

end ODERootData

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {z y : ℝ}
include S H T

theorem combinedJ_nonneg (hz : z ∈ Icc (-R.D) R.D) : 0 ≤ R.combinedJ z := by
  rcases hz.2.eq_or_lt with rfl | h
  · exact (S.combinedJ_D H T).ge
  · exact (S.combinedJ_pos H T ⟨hz.1, h⟩).le

theorem combinedJSlope_nonpos (hz : z ∈ Icc (-R.D) R.D) : R.combinedJSlope z ≤ 0 := by
  rcases hz.2.eq_or_lt with rfl | h
  · exact (S.combinedJSlope_D H T).le
  · exact (S.combinedJSlope_neg H T ⟨hz.1, h⟩).le

theorem combinedJ_le_combinedW_of_bracket (hz : z ∈ Icc (-R.D) R.D) (hs : 1 < R.U_star * sin z)
    (hy : y ∈ Ico (0 : ℝ) 1) : R.combinedJ z ≤ R.combinedW z y := by
  have ha := (abs_of_nonneg hy.1).trans_lt hy.2
  have hc : ODE.c y ≤ 1 := (cos_arcsin y).symm.trans_le (cos_le_one _)
  rw [R.combinedW_expansion z ha, sub_eq_add_neg]
  have hj := mul_nonpos_of_nonneg_of_nonpos hy.1 (S.combinedJSlope_nonpos H T hz)
  exact (le_add_of_nonneg_right (neg_nonneg.mpr hj)).trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hc) (ODE.c_pos ha).le)
      (R.supportBracket_pos hz hs hy).le))

theorem combinedW_nonneg_of_bracket (hz : z ∈ Icc (-R.D) R.D) (hs : 1 < R.U_star * sin z)
    (hy : y ∈ Ico (0 : ℝ) 1) : 0 ≤ R.combinedW z y :=
  (S.combinedJ_nonneg H T hz).trans (S.combinedJ_le_combinedW_of_bracket H T hz hs hy)

theorem combinedW_D_eq_zero_iff (hy : y ∈ Ico (0 : ℝ) 1) : R.combinedW R.D y = 0 ↔ y = 0 := by
  have ha := (abs_of_nonneg hy.1).trans_lt hy.2
  have hs : 1 < R.U_star * sin R.D := by linarith only [R.j_initial, R.j_initial_gt]
  have hb := R.supportBracket_pos ⟨neg_le_self R.D_mem.1.le, le_rfl⟩ hs hy
  refine ⟨fun he => ?_, fun h => by rw [h, R.combinedW_zero, S.combinedJ_D H T]⟩
  rw [R.combinedW_expansion R.D ha, S.combinedJ_D H T, S.combinedJSlope_D H T,
    mul_zero, sub_zero, zero_add] at he
  have hc := (div_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_right hb.ne')).resolve_right
    (ODE.c_pos ha).ne'
  have hsq := ODE.c_sq ha
  rw [← sub_eq_zero.mp hc] at hsq
  nlinarith only [hsq]

end UpperSectorSpanCert

namespace SectorSupport

def quartic (a : Fin 5 → ℝ) (u : ℝ) : ℝ := ∑ i : Fin 5, a i * u ^ i.val

theorem quartic_eq (a : Fin 5 → ℝ) (u : ℝ) :
    quartic a u = a 0 + a 1 * u + a 2 * u ^ 2 + a 3 * u ^ 3 + a 4 * u ^ 4 := by
  simp [quartic, Fin.sum_univ_five]

def valueRow (U z j b : ℝ) : Fin 5 → ℝ :=
  ![j, 2 * b, -2 + 2 * U * sin z, 4 * U * cos z - 2 * b, -(2 + 2 * U * sin z + j)]

def slopeRow (U z b d : ℝ) : Fin 5 → ℝ :=
  ![-b, -2 * d, 2 * U * cos z, -4 * U * sin z + 2 * d, -(2 * U * cos z - b)]

end SectorSupport

namespace ODERootData

variable (R : ODERootData) {u y : ℝ}

def supportCoeffs (z : ℝ) : Fin 5 → ℝ :=
  valueRow R.U_star z (R.combinedJ z) (-R.combinedJSlope z)

def supportSlopeCoeffs (z : ℝ) : Fin 5 → ℝ :=
  slopeRow R.U_star z (-R.combinedJSlope z) (R.addedJSecond z)

theorem supportCoeffs_four (z : ℝ) : R.supportCoeffs z 4 = -R.combinedG z := rfl

theorem supportSlopeCoeffs_four (z : ℝ) : R.supportSlopeCoeffs z 4 = -R.combinedGSlope z := by
  simp [supportSlopeCoeffs, slopeRow, combinedGSlope]

theorem supportQuartic_eq (z : ℝ) (hu : u ∈ Icc (0 : ℝ) (3 / 8)) :
    quartic (R.supportCoeffs z) u = (1 - u ^ 4) * R.combinedW z (stateOfTan u) := by
  have hy := stateOfTan_mem hu
  have hn := sub_pos.mpr ((sq_lt_one_iff₀ hu.1).mpr (grid_lt_one hu))
  rw [quartic_eq, R.combinedW_expansion z ((abs_of_nonneg hy.1).trans_lt hy.2), c_stateOfTan hu]
  simp only [supportCoeffs, valueRow, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, stateOfTan]
  field_simp
  ring

theorem supportQuartic_nonneg_iff (z : ℝ) (hu : u ∈ Icc (0 : ℝ) (3 / 8)) :
    0 ≤ quartic (R.supportCoeffs z) u ↔ 0 ≤ R.combinedW z (stateOfTan u) := by
  rw [R.supportQuartic_eq z hu, mul_nonneg_iff_of_pos_left (scale_pos hu)]

theorem combinedW_nonneg_iff_quartic (z : ℝ) (hy : y ∈ Icc 0 R.s) :
    0 ≤ R.combinedW z y ↔ 0 ≤ quartic (R.supportCoeffs z) (halfTan y) := by
  rw [R.supportQuartic_nonneg_iff z (R.halfTan_mem hy),
    stateOfTan_halfTan (Icc_subset_Ico_right R.control_order.2.2 hy)]

end ODERootData

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {z u L : ℝ}
include S H T

theorem supportCoeffs_P (hL : L ∈ Icc 0 R.L_star) :
    R.supportCoeffs (R.P L) = valueRow R.U_star (-R.Q L - L)
      (L ^ 2 * SectorSpan.R_0 L * R.g (R.Q L))
      (L ^ 2 * SectorSpan.R_0 L * R.gSlope (R.Q L)) := by
  rw [ODERootData.supportCoeffs, S.combinedJ_P H T hL, S.combinedJSlope_P H T hL,
    R.combinedG_eq_g (S.Q_mem_trace H T hL), R.combinedGSlope_eq_gSlope (S.Q_mem_trace H T hL),
    SectorSpan.R_eq (R.span_subset_grid hL), neg_mul, neg_neg]
  rfl

theorem supportSlopeCoeffs_P (hL : L ∈ Icc 0 R.L_star) :
    R.supportSlopeCoeffs (R.P L) = slopeRow R.U_star (-R.Q L - L)
      (L ^ 2 * SectorSpan.R_0 L * R.gSlope (R.Q L)) (L * R.addedJSecondFactor (R.Q L) L) := by
  rw [ODERootData.supportSlopeCoeffs, S.combinedJSlope_P H T hL, S.addedJSecond_P H T hL,
    R.combinedGSlope_eq_gSlope (S.Q_mem_trace H T hL), SectorSpan.R_eq (R.span_subset_grid hL),
    neg_mul, neg_neg]
  rfl

theorem hasDerivWithinAt_supportCoeffs (hz : z ∈ Icc R.p R.D) (i : Fin 5) :
    HasDerivWithinAt (fun x => R.supportCoeffs x i) (R.supportSlopeCoeffs z i) (Icc R.p R.D) z := by
  have h := R.added_subset_combined hz
  have hb := (S.hasDerivWithinAt_combinedJSlope_added H T hz).fun_neg
  fin_cases i
  · simpa [ODERootData.supportCoeffs, ODERootData.supportSlopeCoeffs, valueRow, slopeRow] using
      (S.hasDerivWithinAt_combinedJ H T h).mono R.added_subset_combined
  · exact (hb.const_mul 2).congr_deriv (by simp [ODERootData.supportSlopeCoeffs, slopeRow])
  · exact (((hasDerivAt_sin z).const_mul (2 * R.U_star)).const_add (-2)).hasDerivWithinAt
  · refine (((hasDerivAt_cos z).const_mul (4 * R.U_star)).hasDerivWithinAt.fun_sub
      (hb.const_mul 2)).congr_deriv ?_
    simp [ODERootData.supportSlopeCoeffs, slopeRow]
  · simp only [Fin.reduceFinMk, R.supportCoeffs_four, R.supportSlopeCoeffs_four]
    exact ((S.hasDerivWithinAt_combinedG H T h).mono R.added_subset_combined).fun_neg

theorem hasDerivWithinAt_supportQuartic (hz : z ∈ Icc R.p R.D) (u : ℝ) :
    HasDerivWithinAt (fun x => quartic (R.supportCoeffs x) u)
      (quartic (R.supportSlopeCoeffs z) u) (Icc R.p R.D) z :=
  HasDerivWithinAt.fun_sum (fun i _ => (S.hasDerivWithinAt_supportCoeffs H T hz i).mul_const
    (u ^ i.val))

end UpperSectorSpanCert

namespace UpperTraceCert

variable {R : ODERootData} (T : UpperTraceCert R) {u : ℝ}
include T

theorem supportQuartic_nonneg_p (hu : u ∈ Icc (0 : ℝ) (3 / 8)) :
    0 ≤ quartic (R.supportCoeffs R.p) u :=
  (R.supportQuartic_nonneg_iff R.p hu).mpr (T.combinedW_nonneg_p (stateOfTan_mem hu))

end UpperTraceCert

end DelaunayDirect
