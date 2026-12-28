module

public import DelaunayDirect.NumericInterface.UpperSectorExtension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {z : ℝ}

def combinedJ (z : ℝ) : ℝ := if z ≤ R.p then R.j z else R.addedJ z

def combinedJSlope (z : ℝ) : ℝ := if z ≤ R.p then R.jSlope z else R.addedJSlope z

def combinedF (z : ℝ) : ℝ := 1 + R.U_star * sin z + R.combinedJ z

def combinedFSlope (z : ℝ) : ℝ := R.U_star * cos z + R.combinedJSlope z

def combinedG (z : ℝ) : ℝ := 2 + 2 * R.U_star * sin z + R.combinedJ z

def combinedGSlope (z : ℝ) : ℝ := 2 * R.U_star * cos z + R.combinedJSlope z

def combinedRho (z : ℝ) : ℝ := R.combinedFSlope z / (R.U_star * cos z)

theorem trace_subset_combined : Icc (-R.D) R.p ⊆ Icc (-R.D) R.D :=
  Icc_subset_Icc le_rfl R.p_lt_D.le

theorem added_subset_combined : Icc R.p R.D ⊆ Icc (-R.D) R.D :=
  Icc_subset_Icc R.p_mem.1 le_rfl

theorem one_lt_price_cos_combined (hz : z ∈ Icc (-R.D) R.D) : 1 < R.U_star * cos z := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z)
    (show R.D ≤ π by linarith [R.D_mem.2, two_le_pi]) (abs_le.mpr hz)
  rw [cos_abs] at hc
  exact R.one_lt_price_cos_D.trans_le (mul_le_mul_of_nonneg_left hc R.price_pos.le)

theorem combinedRho_eq_one_add (hz : z ∈ Icc (-R.D) R.D) :
    R.combinedRho z = 1 + R.combinedJSlope z / (R.U_star * cos z) := by
  rw [combinedRho, combinedFSlope, add_div,
    div_self (zero_lt_one.trans (R.one_lt_price_cos_combined hz)).ne']

theorem combinedJ_eq_j (hz : z ∈ Icc (-R.D) R.p) : R.combinedJ z = R.j z :=
  ite_eq_left hz.2

theorem combinedJSlope_eq_jSlope (hz : z ∈ Icc (-R.D) R.p) :
    R.combinedJSlope z = R.jSlope z := ite_eq_left hz.2

theorem combinedF_eq_f (hz : z ∈ Icc (-R.D) R.p) : R.combinedF z = R.f z := by
  rw [combinedF, R.combinedJ_eq_j hz, j]
  ring

theorem combinedFSlope_eq_slope (hz : z ∈ Icc (-R.D) R.p) :
    R.combinedFSlope z = R.slope z := by
  rw [combinedFSlope, R.combinedJSlope_eq_jSlope hz, jSlope, add_sub_cancel]

theorem combinedG_eq_g (hz : z ∈ Icc (-R.D) R.p) : R.combinedG z = R.g z := by
  rw [combinedG, R.combinedJ_eq_j hz, j, g]
  ring

theorem combinedGSlope_eq_gSlope (hz : z ∈ Icc (-R.D) R.p) :
    R.combinedGSlope z = R.gSlope z := by
  rw [combinedGSlope, R.combinedJSlope_eq_jSlope hz, jSlope, gSlope]
  ring

theorem combinedRho_eq_rho (hz : z ∈ Icc (-R.D) R.p) : R.combinedRho z = R.rho z := by
  rw [combinedRho, R.combinedFSlope_eq_slope hz, rho]

private theorem hasDerivWithinAt_combinedRho_of_slope {s : Set ℝ} {d : ℝ}
    (hz : z ∈ Icc (-R.D) R.D) (hj : HasDerivWithinAt R.combinedJSlope d s z) :
    HasDerivWithinAt R.combinedRho
      ((d + R.combinedJSlope z * tan z) / (R.U_star * cos z)) s z := by
  have hd := (zero_lt_one.trans (R.one_lt_price_cos_combined hz)).ne'
  obtain ⟨hu, hc⟩ := mul_ne_zero_iff.mp hd
  have h := ((hasDerivAt_cos z).const_mul R.U_star).hasDerivWithinAt (s := s)
  refine ((h.fun_add hj).fun_div h hd).congr_deriv ?_
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

theorem hasDerivWithinAt_combinedJSlope_trace (hz : z ∈ Icc (-R.D) R.p) :
    HasDerivWithinAt R.combinedJSlope (R.jSecond z) (Icc (-R.D) R.p) z :=
  (R.hasDerivAt_jSlope hz).hasDerivWithinAt.congr_of_mem
    (fun _ hx => R.combinedJSlope_eq_jSlope hx) hz

theorem hasDerivWithinAt_combinedGSlope_trace (hz : z ∈ Icc (-R.D) R.p) :
    HasDerivWithinAt R.combinedGSlope (R.gSecond z) (Icc (-R.D) R.p) z :=
  (R.hasDerivAt_gSlope hz).hasDerivWithinAt.congr_of_mem
    (fun _ hx => R.combinedGSlope_eq_gSlope hx) hz

end ODERootData

namespace UpperSectorSpanCert

open ODERootData

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {z L : ℝ}
include S H T

theorem combinedJ_eq_addedJ (hz : z ∈ Icc R.p R.D) : R.combinedJ z = R.addedJ z := by
  rcases hz.1.eq_or_lt with h | h
  · rw [← h, R.combinedJ_eq_j R.p_mem, S.addedJ_p H T]
  · exact ite_eq_right h.not_ge

theorem combinedJSlope_eq_addedJSlope (hz : z ∈ Icc R.p R.D) :
    R.combinedJSlope z = R.addedJSlope z := by
  rcases hz.1.eq_or_lt with h | h
  · rw [← h, R.combinedJSlope_eq_jSlope R.p_mem, S.addedJSlope_p H T]
  · exact ite_eq_right h.not_ge

theorem combinedG_added (hz : z ∈ Icc R.p R.D) :
    R.combinedG z = 2 + 2 * R.U_star * sin z + R.addedJ z := by
  rw [combinedG, S.combinedJ_eq_addedJ H T hz]

theorem combinedGSlope_added (hz : z ∈ Icc R.p R.D) :
    R.combinedGSlope z = 2 * R.U_star * cos z + R.addedJSlope z := by
  rw [combinedGSlope, S.combinedJSlope_eq_addedJSlope H T hz]

theorem combinedRho_added (hz : z ∈ Icc R.p R.D) :
    R.combinedRho z = 1 + R.addedJSlope z / (R.U_star * cos z) := by
  rw [R.combinedRho_eq_one_add (R.added_subset_combined hz), S.combinedJSlope_eq_addedJSlope H T hz]

theorem combinedJ_P (hL : L ∈ Icc 0 R.L_star) :
    R.combinedJ (R.P L) = SectorSpan.R L * R.combinedG (R.Q L) := by
  rw [S.combinedJ_eq_addedJ H T (S.P_mem H T hL), S.addedJ_P H T hL,
    R.combinedG_eq_g (S.Q_mem_trace H T hL)]

theorem combinedJSlope_P (hL : L ∈ Icc 0 R.L_star) :
    R.combinedJSlope (R.P L) = -SectorSpan.R L * R.combinedGSlope (R.Q L) := by
  rw [S.combinedJSlope_eq_addedJSlope H T (S.P_mem H T hL), S.addedJSlope_P H T hL,
    R.combinedGSlope_eq_gSlope (S.Q_mem_trace H T hL)]

theorem combinedJ_D : R.combinedJ R.D = 0 := by
  rw [S.combinedJ_eq_addedJ H T ⟨R.p_lt_D.le, le_rfl⟩, S.addedJ_D H T]

theorem combinedJSlope_D : R.combinedJSlope R.D = 0 := by
  rw [S.combinedJSlope_eq_addedJSlope H T ⟨R.p_lt_D.le, le_rfl⟩, S.addedJSlope_D H T]

theorem combinedRho_D : R.combinedRho R.D = 1 := by
  rw [S.combinedRho_added H T ⟨R.p_lt_D.le, le_rfl⟩, S.addedJSlope_D H T, zero_div, add_zero]

theorem combinedJ_pos (hz : z ∈ Ico (-R.D) R.D) : 0 < R.combinedJ z := by
  rcases le_total z R.p with h | h
  · rw [R.combinedJ_eq_j ⟨hz.1, h⟩]
    exact T.j_pos z ⟨hz.1, h⟩
  · rw [S.combinedJ_eq_addedJ H T ⟨h, hz.2.le⟩]
    exact S.addedJ_pos H T ⟨h, hz.2⟩

theorem combinedJSlope_neg (hz : z ∈ Ico (-R.D) R.D) : R.combinedJSlope z < 0 := by
  rcases le_total z R.p with h | h
  · rw [R.combinedJSlope_eq_jSlope ⟨hz.1, h⟩]
    exact T.jSlope_neg ⟨hz.1, h⟩
  · rw [S.combinedJSlope_eq_addedJSlope H T ⟨h, hz.2.le⟩]
    exact S.addedJSlope_neg H T ⟨h, hz.2⟩

theorem hasDerivWithinAt_combinedJ (hz : z ∈ Icc (-R.D) R.D) :
    HasDerivWithinAt R.combinedJ (R.combinedJSlope z) (Icc (-R.D) R.D) z := by
  have left (h : z ∈ Icc (-R.D) R.p) :
      HasDerivWithinAt R.combinedJ (R.combinedJSlope z) (Icc (-R.D) R.p) z := by
    rw [R.combinedJSlope_eq_jSlope h]
    exact (R.hasDerivAt_j h).hasDerivWithinAt.congr_of_mem (fun _ hx => R.combinedJ_eq_j hx) h
  have right (h : z ∈ Icc R.p R.D) :
      HasDerivWithinAt R.combinedJ (R.combinedJSlope z) (Icc R.p R.D) z := by
    rw [S.combinedJSlope_eq_addedJSlope H T h]
    exact (S.hasDerivWithinAt_addedJ H T h).congr_of_mem (fun _ hx => S.combinedJ_eq_addedJ H T hx) h
  rcases lt_trichotomy z R.p with h | h | h
  · apply (left ⟨hz.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)] with x hx hxp
    exact ⟨hx.1, hxp⟩
  · rw [← Icc_union_Icc_eq_Icc R.p_mem.1 R.p_lt_D.le]
    exact (left ⟨hz.1, h.le⟩).union (right ⟨h.ge, hz.2⟩)
  · apply (right ⟨h.le, hz.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h)] with x hx hpx
    exact ⟨hpx, hx.2⟩

theorem hasDerivWithinAt_combinedF (hz : z ∈ Icc (-R.D) R.D) :
    HasDerivWithinAt R.combinedF (R.combinedFSlope z) (Icc (-R.D) R.D) z :=
  (((hasDerivAt_sin z).const_mul R.U_star).const_add 1).hasDerivWithinAt.fun_add
    (S.hasDerivWithinAt_combinedJ H T hz)

theorem hasDerivWithinAt_combinedG (hz : z ∈ Icc (-R.D) R.D) :
    HasDerivWithinAt R.combinedG (R.combinedGSlope z) (Icc (-R.D) R.D) z :=
  (((hasDerivAt_sin z).const_mul (2 * R.U_star)).const_add 2).hasDerivWithinAt.fun_add
    (S.hasDerivWithinAt_combinedJ H T hz)

theorem derivWithin_combinedJ (hz : z ∈ Icc (-R.D) R.D) :
    derivWithin R.combinedJ (Icc (-R.D) R.D) z = R.combinedJSlope z :=
  (S.hasDerivWithinAt_combinedJ H T hz).derivWithin (uniqueDiffOn_Icc (neg_lt_self R.D_mem.1) z hz)

theorem continuousOn_combinedJSlope : ContinuousOn R.combinedJSlope (Icc (-R.D) R.D) := by
  have h : ContinuousOn R.jSlope (Icc (-R.D) R.p) :=
    fun _ hz => (R.hasDerivAt_jSlope hz).continuousAt.continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc R.p_mem.1 R.p_lt_D.le]
  exact (h.congr (fun _ hz => R.combinedJSlope_eq_jSlope hz)).union_of_isClosed
    ((S.continuousOn_addedJSlope H T).congr (fun _ hz => S.combinedJSlope_eq_addedJSlope H T hz))
    isClosed_Icc isClosed_Icc

theorem contDiffOn_combinedJ : ContDiffOn ℝ 1 R.combinedJ (Icc (-R.D) R.D) := by
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (neg_lt_self R.D_mem.1))).mpr ⟨?_, ?_⟩
  · exact fun _ hz => (S.hasDerivWithinAt_combinedJ H T hz).differentiableWithinAt
  · exact (S.continuousOn_combinedJSlope H T).congr (fun _ hz => S.derivWithin_combinedJ H T hz)

theorem contDiffOn_combinedG : ContDiffOn ℝ 1 R.combinedG (Icc (-R.D) R.D) :=
  (contDiffOn_const.add (contDiffOn_const.mul contDiff_sin.contDiffOn)).add
    (S.contDiffOn_combinedJ H T)

theorem continuousOn_combinedFSlope : ContinuousOn R.combinedFSlope (Icc (-R.D) R.D) :=
  (continuous_cos.continuousOn.const_mul R.U_star).add (S.continuousOn_combinedJSlope H T)

theorem continuousOn_combinedRho : ContinuousOn R.combinedRho (Icc (-R.D) R.D) :=
  (S.continuousOn_combinedFSlope H T).div (continuous_cos.continuousOn.const_mul R.U_star)
    (fun _ hz => (zero_lt_one.trans (R.one_lt_price_cos_combined hz)).ne')

theorem hasDerivWithinAt_combinedJSlope_added (hz : z ∈ Icc R.p R.D) :
    HasDerivWithinAt R.combinedJSlope (R.addedJSecond z) (Icc R.p R.D) z :=
  (S.hasDerivWithinAt_addedJSlope H T hz).congr_of_mem
    (fun _ hx => S.combinedJSlope_eq_addedJSlope H T hx) hz

theorem hasDerivWithinAt_combinedGSlope_added (hz : z ∈ Icc R.p R.D) :
    HasDerivWithinAt R.combinedGSlope (R.addedJSecond z - 2 * R.U_star * sin z) (Icc R.p R.D) z := by
  refine (((hasDerivAt_cos z).const_mul (2 * R.U_star)).hasDerivWithinAt.fun_add
    (S.hasDerivWithinAt_combinedJSlope_added H T hz)).congr_deriv ?_
  rw [mul_neg, add_comm, sub_eq_add_neg]

theorem hasDerivWithinAt_combinedRho_added (hz : z ∈ Icc R.p R.D) :
    HasDerivWithinAt R.combinedRho
      ((R.addedJSecond z + R.addedJSlope z * tan z) / (R.U_star * cos z)) (Icc R.p R.D) z := by
  rw [← S.combinedJSlope_eq_addedJSlope H T hz]
  exact R.hasDerivWithinAt_combinedRho_of_slope (R.added_subset_combined hz)
    (S.hasDerivWithinAt_combinedJSlope_added H T hz)

end UpperSectorSpanCert

end DelaunayDirect
