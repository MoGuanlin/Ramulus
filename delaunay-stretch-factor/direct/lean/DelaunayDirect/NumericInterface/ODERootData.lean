module

public import DelaunayDirect.NumericInterface.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

def ODE.InRootBox (U σ₀ p s t : ℝ) : Prop :=
  |U - 1.5934986018461821| ≤ 1 / 10 ^ 11 ∧
  |σ₀ - 0.87683692369486865| ≤ 1 / 10 ^ 11 ∧
  |p - (-0.28390762454509216)| ≤ 1 / 10 ^ 11 ∧
  |s - 0.65354083008355601| ≤ 1 / 10 ^ 11 ∧
  |t - 0.029354059313043454| ≤ 1 / 10 ^ 11

structure ODERootData where
  D : ℝ
  U_star : ℝ
  sigma_0 : ℝ
  p : ℝ
  s : ℝ
  t_star : ℝ
  sigma : ℝ → ℝ
  cos_D : cos D = D
  D_mem : D ∈ Ioo (0 : ℝ) 1
  cos_signs : 0.7390851332151605 < cos 0.7390851332151605 ∧
    cos 0.7390851332151607 < 0.7390851332151607
  box : ODE.InRootBox U_star sigma_0 p s t_star
  price_bracket : 1.59349860184618 < U_star ∧ U_star < 1.59349860184619
  initial : sigma (-D) = sigma_0
  ode : ∀ z ∈ Icc (-D) p, HasDerivAt sigma (ODE.G U_star z (sigma z)) z
  state : ∀ z ∈ Icc (-D) p, sigma z ∈ Ioo (0 : ℝ) 1
  denom_neg : ∀ z ∈ Icc (-D) p, ODE.denom U_star z (sigma z) < 0
  contact : ODE.C s t_star = 0
  balance : ODE.N U_star (ODE.f U_star sigma) p s t_star = 0
  stationary_p : ODE.Np U_star (ODE.slope U_star sigma) p s t_star = 0
  stationary_st :
    ODE.Ns U_star (ODE.f U_star sigma) (ODE.slope U_star sigma) p s t_star * ODE.Ct t_star -
    ODE.Nt U_star (ODE.f U_star sigma) (ODE.slope U_star sigma) p s t_star * ODE.Cs s = 0
  matching : ODE.f U_star sigma (-D) + 1 - U_star * sin D = 0

namespace ODERootData

variable (R : ODERootData)

def q : ℝ := ODE.q R.p R.s R.t_star

abbrev f : ℝ → ℝ := ODE.f R.U_star R.sigma

abbrev slope : ℝ → ℝ := ODE.slope R.U_star R.sigma

private theorem cos_sub_strictAntiOn : StrictAntiOn (fun x => cos x - x) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hc := cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith [hy.2, two_le_pi]) hxy.le
  linarith

theorem D_bracket : 0.7390851332151605 < R.D ∧ R.D < 0.7390851332151607 := by
  have hlo : 0.7390851332151605 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hhi : 0.7390851332151607 ∈ Ioo (0 : ℝ) 1 := by norm_num
  rw [← cos_sub_strictAntiOn.lt_iff_gt R.D_mem hlo, ← cos_sub_strictAntiOn.lt_iff_gt hhi R.D_mem]
  simpa only [R.cos_D, sub_self, sub_pos, sub_neg] using R.cos_signs

theorem price_bounds : 1 < R.U_star ∧ R.U_star < 1.6 := by
  constructor <;> linarith [R.price_bracket]

theorem phase_order : -R.D < R.q ∧ R.q < R.p ∧ R.p < -R.D + 0.456 ∧ R.p < 0 := by
  have hb := R.box
  simp only [ODE.InRootBox, abs_le] at hb
  unfold q ODE.q
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [R.D_bracket]

theorem control_order : 0 < R.t_star ∧ R.t_star < R.s ∧ R.s < 1 := by
  have hb := R.box
  simp only [ODE.InRootBox, abs_le] at hb
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem q_mem : R.q ∈ Icc (-R.D) R.p := ⟨R.phase_order.1.le, R.phase_order.2.1.le⟩

theorem p_mem : R.p ∈ Icc (-R.D) R.p := ⟨R.q_mem.1.trans R.q_mem.2, le_rfl⟩

theorem sigma_0_mem : R.sigma_0 ∈ Ioo (0 : ℝ) 1 := by
  rw [← R.initial]
  exact R.state _ ⟨le_rfl, R.p_mem.1⟩

variable {z : ℝ}

theorem abs_sigma_lt (hz : z ∈ Icc (-R.D) R.p) : |R.sigma z| < 1 := by
  rw [abs_of_pos (R.state z hz).1]
  exact (R.state z hz).2

theorem hasDerivAt_f (hz : z ∈ Icc (-R.D) R.p) : HasDerivAt R.f (R.slope z) z :=
  ODE.hasDerivAt_f (R.ode z hz) (R.abs_sigma_lt hz) (R.state z hz).1.ne' (R.denom_neg z hz).ne

theorem hasDerivAt_slope (hz : z ∈ Icc (-R.D) R.p) :
    HasDerivAt R.slope ((R.slope z - ODE.Fz R.U_star z (R.sigma z)) / R.sigma z) z :=
  ODE.hasDerivAt_slope (R.ode z hz) (R.abs_sigma_lt hz) (R.state z hz).1.ne' (R.denom_neg z hz).ne

theorem deriv_f (hz : z ∈ Icc (-R.D) R.p) :
    deriv R.f z = -ODE.Fx R.U_star z (R.sigma z) := (R.hasDerivAt_f hz).deriv

theorem tangent (hz : z ∈ Icc (-R.D) R.p) :
    R.f z - R.sigma z * deriv R.f z = ODE.F R.U_star z (R.sigma z) := by
  rw [R.deriv_f hz]
  simp [f, ODE.f]

theorem f_initial : R.f (-R.D) = R.U_star * sin R.D - 1 := by
  unfold f
  linarith [R.matching]

theorem controls_abs : |R.s| < 1 ∧ |R.t_star| < 1 := by
  rw [abs_lt, abs_lt]
  obtain ⟨ht, hts, hs⟩ := R.control_order
  exact ⟨⟨by linarith, hs⟩, ⟨by linarith, hts.trans hs⟩⟩

theorem contact_angles : arcsin R.s + R.p = arcsin R.t_star - R.q := by
  unfold q ODE.q
  have h := R.contact
  unfold ODE.C at h
  linarith

private theorem contact_trig :
    ODE.c R.s * cos R.p - R.s * sin R.p = ODE.c R.t_star * cos R.q + R.t_star * sin R.q ∧
    R.s * cos R.p + ODE.c R.s * sin R.p = R.t_star * cos R.q - ODE.c R.t_star * sin R.q := by
  obtain ⟨hs, ht⟩ := R.controls_abs
  simpa only [cos_add, cos_sub, sin_add, sin_sub, cos_arcsin, ODE.c,
    sin_arcsin (abs_lt.mp hs).1.le (abs_lt.mp hs).2.le,
    sin_arcsin (abs_lt.mp ht).1.le (abs_lt.mp ht).2.le] using
      And.intro (congrArg cos R.contact_angles) (congrArg sin R.contact_angles)

theorem contact_matches :
    R.s * (R.f R.p - 1 - R.U_star * sin R.p) =
      R.t_star * (R.f R.q + 1 + R.U_star * sin R.q) ∧
    R.s * (R.slope R.p - R.U_star * cos R.p) =
      -R.t_star * (R.slope R.q + R.U_star * cos R.q) := by
  obtain ⟨hc, hs⟩ := R.contact_trig
  have hC := R.contact
  have hN := R.balance
  have hp := R.stationary_p
  unfold ODE.C at hC
  unfold ODE.N at hN
  unfold ODE.Np ODE.Nq at hp
  unfold q at hc hs ⊢
  unfold f slope
  constructor
  · linear_combination hC - hN + R.U_star * hc
  · linear_combination -hp - R.U_star * hs

theorem stationary_on_contact {P S T : ℝ → ℝ} {a dp ds dt : ℝ}
    (hP : HasDerivAt P dp a) (hS : HasDerivAt S ds a) (hT : HasDerivAt T dt a)
    (hp : P a = R.p) (hs : S a = R.s) (ht : T a = R.t_star)
    (hc : HasDerivAt (fun r => ODE.C (S r) (T r)) 0 a) :
    HasDerivAt (fun r => ODE.N R.U_star R.f (P r) (S r) (T r)) 0 a := by
  have hs' : |S a| < 1 := hs.symm ▸ R.controls_abs.1
  have ht' : |T a| < 1 := ht.symm ▸ R.controls_abs.2
  have htan := (ODE.hasDerivAt_C hS hT hs' ht').unique hc
  rw [hs, ht] at htan
  refine (ODE.hasDerivAt_N (φ' := R.slope) R.U_star hP hS hT hs' ht'
    (R.hasDerivAt_f (by rw [hp]; exact R.p_mem))
    (R.hasDerivAt_f (by rw [hp, hs, ht]; exact R.q_mem))).congr_deriv ?_
  rw [hp, hs, ht, R.stationary_p]
  have hct : ODE.Ct R.t_star < 0 := by
    unfold ODE.Ct
    linarith [one_div_pos.mpr (ODE.c_pos R.controls_abs.2)]
  apply mul_right_cancel₀ hct.ne
  linear_combination ds * R.stationary_st +
    ODE.Nt R.U_star R.f R.slope R.p R.s R.t_star * htan

end ODERootData

end DelaunayDirect
