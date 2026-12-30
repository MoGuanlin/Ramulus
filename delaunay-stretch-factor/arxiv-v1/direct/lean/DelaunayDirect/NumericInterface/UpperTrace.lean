module

public import DelaunayDirect.NumericInterface.ODERootData
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {z : ℝ}

def g (z : ℝ) : ℝ := R.f z + 1 + R.U_star * sin z

def j (z : ℝ) : ℝ := R.f z - 1 - R.U_star * sin z

def rho (z : ℝ) : ℝ := R.slope z / (R.U_star * cos z)

def gamma (z : ℝ) : ℝ := arcsin (R.sigma z)

def fSecond (z : ℝ) : ℝ := (R.slope z - ODE.Fz R.U_star z (R.sigma z)) / R.sigma z

def gSlope (z : ℝ) : ℝ := R.slope z + R.U_star * cos z

def jSlope (z : ℝ) : ℝ := R.slope z - R.U_star * cos z

theorem g_initial : R.g (-R.D) = 0 := by
  rw [g, R.f_initial, sin_neg]
  ring

theorem j_initial : R.j (-R.D) = 2 * (R.U_star * sin R.D - 1) := by
  rw [j, R.f_initial, sin_neg]
  ring

theorem hasDerivAt_g (hz : z ∈ Icc (-R.D) R.p) : HasDerivAt R.g (R.gSlope z) z :=
  ((R.hasDerivAt_f hz).add_const 1).fun_add ((hasDerivAt_sin z).const_mul R.U_star)

theorem hasDerivAt_j (hz : z ∈ Icc (-R.D) R.p) : HasDerivAt R.j (R.jSlope z) z :=
  ((R.hasDerivAt_f hz).sub_const 1).fun_sub ((hasDerivAt_sin z).const_mul R.U_star)

theorem hasDerivAt_gSlope (hz : z ∈ Icc (-R.D) R.p) :
    HasDerivAt R.gSlope (R.fSecond z - R.U_star * sin z) z := by
  rw [sub_eq_add_neg, ← mul_neg]
  exact (R.hasDerivAt_slope hz).fun_add ((hasDerivAt_cos z).const_mul R.U_star)

theorem hasDerivAt_jSlope (hz : z ∈ Icc (-R.D) R.p) :
    HasDerivAt R.jSlope (R.fSecond z + R.U_star * sin z) z := by
  rw [← sub_neg_eq_add, ← mul_neg]
  exact (R.hasDerivAt_slope hz).fun_sub ((hasDerivAt_cos z).const_mul R.U_star)

theorem price_pos : 0 < R.U_star := zero_lt_one.trans R.price_bounds.1

theorem D_le_cos (hz : z ∈ Icc (-R.D) R.p) : R.D ≤ cos z := by
  have hn := hz.2.trans R.phase_order.2.2.2.le
  have hc := cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr hn)
    (show R.D ≤ π by linarith [R.D_mem.2, two_le_pi]) (neg_le.mp hz.1)
  simpa only [cos_neg, R.cos_D] using hc

theorem phase_cos_pos (hz : z ∈ Icc (-R.D) R.p) : 0 < cos z :=
  R.D_mem.1.trans_le (R.D_le_cos hz)

theorem leading_pos (z : ℝ) : 0 < 2 + R.U_star * sin z := by
  linarith [mul_le_mul_of_nonneg_left (neg_one_le_sin z) R.price_pos.le, R.price_bounds.2]

theorem constant_pos (hz : z ∈ Icc (-R.D) R.p) : 0 < 1 - R.U_star * sin z := by
  have hs := sin_neg_of_neg_of_neg_pi_lt (hz.2.trans_lt R.phase_order.2.2.2)
    (by linarith [hz.1, R.D_mem.2, two_le_pi])
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg R.price_pos hs).trans zero_lt_one)

theorem one_lt_price_cos (hz : z ∈ Icc (-R.D) R.p) : 1 < R.U_star * cos z := by
  calc
    1 < (1.5 : ℝ) * 0.7 := by norm_num
    _ ≤ R.U_star * cos z := mul_le_mul (by linarith [R.price_bracket.1])
      (by linarith [R.D_bracket.1, R.D_le_cos hz]) (by norm_num) R.price_pos.le

theorem denom_zero_pos (hz : z ∈ Icc (-R.D) R.p) : 0 < ODE.denom R.U_star z 0 := by
  simpa [ODE.denom] using R.constant_pos hz

theorem denom_one_neg (hz : z ∈ Icc (-R.D) R.p) : ODE.denom R.U_star z 1 < 0 := by
  unfold ODE.denom
  linarith [R.one_lt_price_cos hz]

theorem hasDerivAt_rho (hz : z ∈ Icc (-R.D) R.p) :
    HasDerivAt R.rho ((R.fSecond z + R.slope z * tan z) / (R.U_star * cos z)) z := by
  have hu := R.price_pos.ne'
  have hc := (R.phase_cos_pos hz).ne'
  refine ((R.hasDerivAt_slope hz).fun_div ((hasDerivAt_cos z).const_mul R.U_star)
    (mul_ne_zero hu hc)).congr_deriv ?_
  rw [tan_eq_sin_div_cos, fSecond]
  field_simp
  ring

end ODERootData

structure UpperTraceCert (R : ODERootData) : Prop where
  sigma_bounds : ∀ z ∈ Icc (-R.D) R.p, R.sigma z ∈ Ioo 0.55 0.89
  denom_lt : ∀ z ∈ Icc (-R.D) R.p, ODE.denom R.U_star z (R.sigma z) < -0.25
  speed_bounds : ∀ z ∈ Icc (-R.D) R.p, ODE.G R.U_star z (R.sigma z) ∈ Ioo (-1) 0
  j_pos : ∀ z ∈ Icc (-R.D) R.p, 0 < R.j z
  rho_bounds : ∀ z ∈ Icc (-R.D) R.p, R.rho z ∈ Ioo 0.60 0.94
  projection_bound : ∀ z ∈ Icc (-R.D) R.p, 0.25 < R.fSecond z + R.slope z * tan z
  sigma_p : R.sigma R.p ∈ Ioo 0.5611 0.5612
  sigma_q : R.sigma R.q ∈ Ioo 0.6352 0.6353

namespace UpperTraceCert

variable {R : ODERootData} (C : UpperTraceCert R) {z : ℝ}
include C

theorem deriv_rho_pos (hz : z ∈ Icc (-R.D) R.p) : 0 < deriv R.rho z := by
  rw [(R.hasDerivAt_rho hz).deriv]
  exact div_pos (lt_trans (by norm_num) (C.projection_bound z hz))
    (zero_lt_one.trans (R.one_lt_price_cos hz))

theorem strictMonoOn_rho : StrictMonoOn R.rho (Icc (-R.D) R.p) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hz => (R.hasDerivAt_rho hz).continuousAt.continuousWithinAt)
    (fun _ hz => C.deriv_rho_pos (interior_subset hz))

theorem slope_bounds (hz : z ∈ Icc (-R.D) R.p) :
    0 < R.slope z ∧ R.slope z < R.U_star * cos z := by
  have h := zero_lt_one.trans (R.one_lt_price_cos hz)
  have hlo : 0 < R.rho z := lt_trans (by norm_num) (C.rho_bounds z hz).1
  have hhi : R.rho z < 1 := lt_trans (C.rho_bounds z hz).2 (by norm_num)
  simpa using And.intro ((lt_div_iff₀ h).mp hlo) ((div_lt_iff₀ h).mp hhi)

theorem gSlope_pos (hz : z ∈ Icc (-R.D) R.p) : 0 < R.gSlope z :=
  add_pos (C.slope_bounds hz).1 (zero_lt_one.trans (R.one_lt_price_cos hz))

theorem jSlope_neg (hz : z ∈ Icc (-R.D) R.p) : R.jSlope z < 0 :=
  sub_neg.mpr (C.slope_bounds hz).2

theorem strictMonoOn_g : StrictMonoOn R.g (Icc (-R.D) R.p) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hz => (R.hasDerivAt_g hz).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [(R.hasDerivAt_g (interior_subset hz)).deriv]
  exact C.gSlope_pos (interior_subset hz)

theorem g_nonneg (hz : z ∈ Icc (-R.D) R.p) : 0 ≤ R.g z := by
  rw [← R.g_initial]
  exact C.strictMonoOn_g.monotoneOn ⟨le_rfl, R.p_mem.1⟩ hz hz.1

theorem strictAntiOn_sigma : StrictAntiOn R.sigma (Icc (-R.D) R.p) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun z hz => (R.ode z hz).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [(R.ode z (interior_subset hz)).deriv]
  exact (C.speed_bounds z (interior_subset hz)).2

end UpperTraceCert

end DelaunayDirect
