module

public import DelaunayDirect.NumericInterface.UpperSectorSupport
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

structure UpperWallSupportCert (R : ODERootData) : Prop where
  Fx_s_add_price_cos_neg : ∀ z ∈ Icc R.p R.D, ODE.Fx R.U_star z R.s + R.U_star * cos z < 0
  denom_s_neg : ∀ z ∈ Icc R.p R.D, ODE.denom R.U_star z R.s < 0

theorem ODE.denom_eq_quadratic (U z y : ℝ) :
    ODE.denom U z y = (2 + U * sin z) * y ^ 2 - 3 * U * cos z * y + 1 - U * sin z := by
  unfold ODE.denom
  ring

namespace ODERootData

variable (R : ODERootData) {z y : ℝ}

theorem s_pos : 0 < R.s := R.control_order.1.trans R.control_order.2.1

theorem abs_lt_one_of_s_le (hy : y ∈ Ico R.s 1) : |y| < 1 :=
  (abs_of_pos (R.s_pos.trans_le hy.1)).trans_lt hy.2

theorem denom_one_neg_combined (hz : z ∈ Icc (-R.D) R.D) : ODE.denom R.U_star z 1 < 0 := by
  calc
    _ = 3 * (1 - R.U_star * cos z) := by rw [ODE.denom_eq_quadratic]; ring
    _ < 0 := mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (R.one_lt_price_cos_combined hz))

end ODERootData

theorem UpperSectorSpanCert.combinedFSlope_le_price_cos (S : UpperSectorSpanCert)
    {R : ODERootData} (H : UpperSectorTraceCert R) (T : UpperTraceCert R)
    {z : ℝ} (hz : z ∈ Icc (-R.D) R.D) : R.combinedFSlope z ≤ R.U_star * cos z :=
  add_le_of_nonpos_right (S.combinedJSlope_nonpos H T hz)

theorem UpperSectorSupportCert.combinedW_pos_s {R : ODERootData} (C : UpperSectorSupportCert R)
    (S : UpperSectorSpanCert) (H : UpperSectorTraceCert R) (T : UpperTraceCert R)
    {z : ℝ} (hz : z ∈ Icc R.p R.D) : 0 < R.combinedW z R.s := by
  have hs := right_mem_Icc.mpr R.s_pos.le
  refine (C.combinedW_nonneg_added S H T hz hs).lt_of_ne ?_
  rw [ne_eq, eq_comm, C.combinedW_eq_zero_iff_added S H T hz hs]
  simp [T.sigma_p_mem.2.ne', R.s_pos.ne']

namespace UpperWallSupportCert

variable {R : ODERootData} (W : UpperWallSupportCert R) {z y : ℝ}
include W

theorem denom_neg (hz : z ∈ Icc R.p R.D) (hy : y ∈ Icc R.s 1) :
    ODE.denom R.U_star z y < 0 :=
  ((R.strictConvexOn_denom z).convexOn.le_max_of_mem_Icc (mem_univ _) (mem_univ _) hy).trans_lt
    (max_lt (W.denom_s_neg z hz) (R.denom_one_neg_combined (R.added_subset_combined hz)))

theorem deriv_Fx_neg (hz : z ∈ Icc R.p R.D) (hy : y ∈ Ico R.s 1) :
    deriv (ODE.Fx R.U_star z) y < 0 := by
  have ha := R.abs_lt_one_of_s_le hy
  rw [(ODE.hasDerivAt_Fx_x R.U_star z ha).deriv]
  exact div_neg_of_neg_of_pos (W.denom_neg hz (mem_Icc_of_Ico hy)) (pow_pos (ODE.c_pos ha) _)

theorem strictAntiOn_Fx (hz : z ∈ Icc R.p R.D) :
    StrictAntiOn (ODE.Fx R.U_star z) (Ico R.s 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ (fun _ hy =>
    W.deriv_Fx_neg hz (interior_subset hy))
  exact fun _ hy =>
    (ODE.hasDerivAt_Fx_x R.U_star z (R.abs_lt_one_of_s_le hy)).continuousAt.continuousWithinAt

theorem Fx_add_price_cos_neg (hz : z ∈ Icc R.p R.D) (hy : y ∈ Ico R.s 1) :
    ODE.Fx R.U_star z y + R.U_star * cos z < 0 := by
  have h := (W.strictAntiOn_Fx hz).antitoneOn (left_mem_Ico.mpr R.control_order.2.2) hy hy.1
  exact (add_le_add_left h _).trans_lt (W.Fx_s_add_price_cos_neg z hz)

variable (C : UpperSectorSupportCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R)
include S H T

theorem deriv_combinedW_pos (hz : z ∈ Icc R.p R.D) (hy : y ∈ Ico R.s 1) :
    0 < deriv (R.combinedW z) y := by
  rw [(R.hasDerivAt_combinedW z (R.abs_lt_one_of_s_le hy)).deriv, sub_eq_add_neg,
    ← neg_add, neg_pos, add_comm]
  have h := S.combinedFSlope_le_price_cos H T (R.added_subset_combined hz)
  exact (add_le_add_right h _).trans_lt (W.Fx_add_price_cos_neg hz hy)

theorem strictMonoOn_combinedW (hz : z ∈ Icc R.p R.D) :
    StrictMonoOn (R.combinedW z) (Ico R.s 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) ?_ (fun _ hy =>
    W.deriv_combinedW_pos S H T hz (interior_subset hy))
  exact fun _ hy =>
    (R.hasDerivAt_combinedW z (R.abs_lt_one_of_s_le hy)).continuousAt.continuousWithinAt

include C

theorem combinedW_pos_of_s_le (hz : z ∈ Icc R.p R.D) (hy : y ∈ Ico R.s 1) :
    0 < R.combinedW z y :=
  (C.combinedW_pos_s S H T hz).trans_le ((W.strictMonoOn_combinedW S H T hz).monotoneOn
    (left_mem_Ico.mpr R.control_order.2.2) hy hy.1)

theorem combinedW_nonneg_added (hz : z ∈ Icc R.p R.D) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ R.combinedW z y := by
  rcases le_total y R.s with h | h
  · exact C.combinedW_nonneg_added S H T hz ⟨hy.1, h⟩
  · exact (W.combinedW_pos_of_s_le C S H T hz ⟨h, hy.2⟩).le

theorem combinedW_nonneg (hz : z ∈ Icc (-R.D) R.D) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ R.combinedW z y := by
  rcases le_total z R.p with h | h
  · exact T.combinedW_nonneg_trace ⟨hz.1, h⟩ hy
  · exact W.combinedW_nonneg_added C S H T ⟨h, hz.2⟩ hy

end UpperWallSupportCert

end DelaunayDirect
