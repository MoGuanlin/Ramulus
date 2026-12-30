module

public import DelaunayDirect.LowerNumericInterface.Angles
public import DelaunayDirect.NumericInterface.UpperWallCapTaylorGrid
public import DelaunayDirect.NumericInterface.UpperTrace
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

structure DirectLowerNumericCert (R : ODERootData) : Prop where
  sigma_bounds : ∀ z ∈ Icc (-R.D) R.p, R.sigma z ∈ Ioo 0.55 0.89
  sigma_late : ∀ z ∈ Icc R.q R.p, R.sigma z < 0.65
  speed_bounds : ∀ z ∈ Icc (-R.D) R.p, ODE.G R.U_star z (R.sigma z) ∈ Ioo (-1) 0

namespace DirectLowerNumericCert

variable {R : ODERootData}

theorem ofUpperTrace (T : UpperTraceCert R) : DirectLowerNumericCert R where
  sigma_bounds := T.sigma_bounds
  sigma_late z hz := by
    have hz' : z ∈ Icc (-R.D) R.p := Icc_subset_Icc_left R.q_mem.1 hz
    exact (T.strictAntiOn_sigma.antitoneOn R.q_mem hz' hz.1).trans_lt
      (T.sigma_q.2.trans (by norm_num))
  speed_bounds := T.speed_bounds

variable (C : DirectLowerNumericCert R) {z : ℝ}
include C

theorem one_add_G_pos (hz : z ∈ Icc (-R.D) R.p) :
    0 < 1 + ODE.G R.U_star z (R.sigma z) := by
  linarith only [(C.speed_bounds z hz).1]

theorem ordinary_lt_contact (hz : z ∈ Icc R.q R.p) :
    arcsin (R.sigma z) < arcsin R.s :=
  arcsin_lt_arcsin (abs_lt.mp (R.abs_sigma_lt (Icc_subset_Icc_left R.q_mem.1 hz))).1.le
    ((C.sigma_late z hz).trans R.lower_controls.2.2.1) R.control_order.2.2.le

theorem exchange_lt_ordinary : arcsin R.t_star < arcsin (R.sigma R.q) :=
  arcsin_lt_arcsin (by linarith [R.control_order.1])
    (R.lower_controls.2.1.trans (C.sigma_bounds R.q R.q_mem).1) (R.state _ R.q_mem).2.le

theorem late_c_bounds (hz : z ∈ Icc R.q R.p) : ODE.c (R.sigma z) ∈ Ioc 0.75 1 := by
  have hx := (R.state z (Icc_subset_Icc_left R.q_mem.1 hz)).1
  refine ⟨(lt_sqrt (by norm_num)).mpr ?_, sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))⟩
  linarith only [(sq_lt_sq₀ hx.le (by norm_num)).mpr (C.sigma_late z hz)]

theorem abs_f_q_lt : |R.f R.q| < 10 := by
  have hq : R.q ∈ Icc R.q R.p := ⟨le_rfl, R.q_mem.2⟩
  have hx : |R.sigma R.q| ≤ 0.65 :=
    (abs_of_pos (R.state _ R.q_mem).1).trans_le (C.sigma_late _ hq).le
  have hU : |R.U_star| ≤ 1.6 := (abs_of_pos R.price_pos).trans_le R.price_bounds.2.le
  have hc := C.late_c_bounds hq
  have hc₀ := ODE.c_pos (R.abs_sigma_lt R.q_mem)
  have hw : |1 - R.sigma R.q ^ 2| ≤ 1 := by
    rw [abs_of_pos (ODE.radicand_pos (R.abs_sigma_lt R.q_mem))]
    exact sub_le_self _ (sq_nonneg _)
  have hsin := abs_sin_le_one R.q
  have hcos := abs_cos_le_one R.q
  have hF : |ODE.F R.U_star R.q (R.sigma R.q)| ≤
      (1 + 1.6 * 0.65 * 1) / 0.75 + 1.6 * 1 * 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hc₀]
      refine div_le_div₀ (by norm_num) ((abs_sub _ _).trans ?_) (by norm_num) hc.1.le
      rw [abs_one, abs_mul, abs_mul]
      gcongr
    · rw [abs_mul, abs_mul, abs_of_pos hc₀]
      gcongr
      exact hc.2
  have hFx : |ODE.Fx R.U_star R.q (R.sigma R.q)| ≤
      (0.65 + 1.6 * 1 + 1.6 * 0.65 * 1 * 1) / 0.75 ^ 3 := by
    rw [ODE.Fx, abs_div, abs_pow, abs_of_pos hc₀]
    refine div_le_div₀ (by norm_num) ((abs_sub _ _).trans ?_) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hc.1.le 3)
    refine add_le_add ((abs_sub _ _).trans ?_) ?_ <;> simp only [abs_mul] <;> gcongr
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  exact (add_le_add hF (mul_le_mul hx hFx (abs_nonneg _) (by norm_num))).trans_lt (by norm_num)

end DirectLowerNumericCert

end DelaunayDirect
