module

public import DelaunayDirect.NumericInterface.UpperInitial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set Filter
open scoped Topology

inductive ContactSide
  | incoming
  | outgoing

namespace ContactSide

def sign : ContactSide → ℝ
  | incoming => 1
  | outgoing => -1

def coord (v : ContactSide) (b : ℝ) : ℝ := b - v.sign * sin b

def w (v : ContactSide) (b : ℝ) : ℝ := 1 - v.sign * cos b

theorem hasStrictDerivAt_coord (v : ContactSide) (b : ℝ) :
    HasStrictDerivAt v.coord (v.w b) b :=
  (hasStrictDerivAt_id b).sub ((hasStrictDerivAt_sin b).const_mul v.sign)

end ContactSide

namespace ODERootData

open ContactSide

variable (R : ODERootData) (v : ContactSide)

def T_star : ℝ := R.A_0 + R.p

def V_star : ℝ := R.s * R.j R.p

def VT_star : ℝ := R.s * R.jSlope R.p

def VC_star : ℝ := (ODE.c R.s * R.j R.p - R.s * R.jSlope R.p) / (1 - ODE.c R.s)

theorem T_star_eq : R.T_star = R.E_0 - R.q := R.contact_angles

theorem V_star_eq : R.V_star = R.t_star * R.g R.q := R.contact_matches.1

theorem VT_star_eq : R.VT_star = -R.t_star * R.gSlope R.q := R.contact_matches.2

theorem sin_A_0 : sin R.A_0 = R.s :=
  sin_arcsin (abs_lt.mp R.controls_abs.1).1.le (abs_lt.mp R.controls_abs.1).2.le

theorem sin_E_0 : sin R.E_0 = R.t_star :=
  sin_arcsin (abs_lt.mp R.controls_abs.2).1.le (abs_lt.mp R.controls_abs.2).2.le

theorem cos_A_0 : cos R.A_0 = ODE.c R.s := cos_arcsin _

theorem cos_E_0 : cos R.E_0 = ODE.c R.t_star := cos_arcsin _

theorem A_0_mem : R.A_0 ∈ Ioo (0 : ℝ) (π / 2) :=
  ⟨arcsin_pos.mpr (R.control_order.1.trans R.control_order.2.1),
    arcsin_lt_pi_div_two.mpr R.control_order.2.2⟩

theorem E_0_mem : R.E_0 ∈ Ioo (0 : ℝ) (π / 2) :=
  ⟨arcsin_pos.mpr R.control_order.1,
    arcsin_lt_pi_div_two.mpr (R.control_order.2.1.trans R.control_order.2.2)⟩

theorem VC_star_eq :
    R.VC_star = (ODE.c R.t_star * R.g R.q + R.t_star * R.gSlope R.q) /
      (1 + ODE.c R.t_star) := by
  have hs := (ODE.c_pos R.controls_abs.1).ne'
  have ht := (ODE.c_pos R.controls_abs.2).ne'
  have hi := (slope_denoms R.A_0_mem).2
  have ho := (slope_denoms R.E_0_mem).1
  rw [R.cos_A_0] at hi
  rw [R.cos_E_0] at ho
  let n := ODE.Nq R.U_star R.slope R.p R.s R.t_star
  have hp : -R.U_star * ODE.c R.s * sin R.p - R.s * R.slope R.p - n = 0 := R.stationary_p
  have hsi : ODE.Ns R.U_star R.f R.slope R.p R.s R.t_star =
      ODE.Cs R.s * (1 + n - R.VC_star) := by
    unfold ODE.Ns ODE.Cs VC_star j jSlope
    unfold n at hp ⊢
    field_simp [hi.ne']
    grind only
  have hto : ODE.Nt R.U_star R.f R.slope R.p R.s R.t_star =
      ODE.Ct R.t_star * (1 + n - (ODE.c R.t_star * R.g R.q + R.t_star * R.gSlope R.q) /
        (1 + ODE.c R.t_star)) := by
    unfold ODE.Nt ODE.Ct g gSlope q n ODE.Nq
    field_simp [ho.ne']
    ring
  have hcs : ODE.Cs R.s ≠ 0 := by
    rw [ODE.Cs, div_sub_one hs]
    exact div_ne_zero hi.ne' hs
  have hct : ODE.Ct R.t_star ≠ 0 := by
    unfold ODE.Ct
    linarith [one_div_pos.mpr (ODE.c_pos R.controls_abs.2)]
  have h := R.stationary_st
  rw [hsi, hto] at h
  apply mul_left_cancel₀ (mul_ne_zero hcs hct)
  linear_combination -h

def capAngle : ContactSide → ℝ
  | incoming => R.A_0
  | outgoing => R.E_0

def capZ : ContactSide → ℝ
  | incoming => R.p
  | outgoing => R.q

theorem capCoord_eq : v.coord (R.capAngle v) = R.C_star := by
  cases v
  · simp only [coord, capAngle, sign, one_mul, R.sin_A_0, C_star]
  · simp only [coord, capAngle, sign, neg_one_mul, sub_neg_eq_add, R.sin_E_0, R.C_star_eq]

theorem capW_pos : 0 < v.w (R.capAngle v) := by
  cases v
  · simpa only [w, capAngle, sign, one_mul] using (slope_denoms R.A_0_mem).2
  · simpa only [w, capAngle, sign, neg_one_mul, sub_neg_eq_add] using (slope_denoms R.E_0_mem).1

def capB : ℝ → ℝ :=
  (v.hasStrictDerivAt_coord (R.capAngle v)).localInverse _ _ _ (R.capW_pos v).ne'

theorem capB_star : R.capB v R.C_star = R.capAngle v := by
  rw [← R.capCoord_eq v]
  exact ((v.hasStrictDerivAt_coord _).eventually_left_inverse (R.capW_pos v).ne').self_of_nhds

theorem eventually_capB : ∀ᶠ C in 𝓝 R.C_star, v.coord (R.capB v C) = C := by
  rw [← R.capCoord_eq v]
  exact (v.hasStrictDerivAt_coord _).eventually_right_inverse (R.capW_pos v).ne'

theorem hasDerivAt_capB :
    HasDerivAt (R.capB v) (v.w (R.capAngle v))⁻¹ R.C_star := by
  rw [← R.capCoord_eq v]
  exact ((v.hasStrictDerivAt_coord _).to_localInverse (R.capW_pos v).ne').hasDerivAt

def capPhase (C T : ℝ) : ℝ := v.sign * (T - R.capB v C)

theorem capPhase_star : R.capPhase v R.C_star R.T_star = R.capZ v := by
  rw [capPhase, R.capB_star]
  cases v
  · simp [sign, capAngle, capZ, T_star]
  · simp [sign, capAngle, capZ, R.T_star_eq]

def jSecond (z : ℝ) : ℝ := R.fSecond z + R.U_star * sin z

def capU : ContactSide → ℝ → ℝ
  | incoming => R.j
  | outgoing => R.g

def capSlope : ContactSide → ℝ → ℝ
  | incoming => R.jSlope
  | outgoing => R.gSlope

def capSecond : ContactSide → ℝ → ℝ
  | incoming => R.jSecond
  | outgoing => R.gSecond

theorem hasDerivAt_capU :
    HasDerivAt (R.capU v) (R.capSlope v (R.capZ v)) (R.capZ v) := by
  cases v
  · exact R.hasDerivAt_j R.p_mem
  · exact R.hasDerivAt_g R.q_mem

theorem hasDerivAt_capSlope :
    HasDerivAt (R.capSlope v) (R.capSecond v (R.capZ v)) (R.capZ v) := by
  cases v
  · exact R.hasDerivAt_jSlope R.p_mem
  · exact R.hasDerivAt_gSlope R.q_mem

def capVC (b z : ℝ) : ℝ :=
  (cos b * R.capU v z - v.sign * sin b * R.capSlope v z) / v.w b

def capVT (b z : ℝ) : ℝ := v.sign * sin b * R.capSlope v z

def capCC : ℝ :=
  let b := R.capAngle v
  let z := R.capZ v
  (-sin b * R.capU v z - 2 * v.sign * cos b * R.capSlope v z + sin b * R.capSecond v z -
    v.sign * sin b * R.capVC v b z) / v.w b ^ 2

def capCT : ℝ :=
  let b := R.capAngle v
  let z := R.capZ v
  (v.sign * cos b * R.capSlope v z - sin b * R.capSecond v z) / v.w b

def capTT : ℝ := sin (R.capAngle v) * R.capSecond v (R.capZ v)

def contactV (C T : ℝ) : ℝ := sin (R.capB v C) * R.capU v (R.capPhase v C T)

def contactVC (C T : ℝ) : ℝ := R.capVC v (R.capB v C) (R.capPhase v C T)

def contactVT (C T : ℝ) : ℝ := R.capVT v (R.capB v C) (R.capPhase v C T)

theorem contact_first_order :
    R.contactV v R.C_star R.T_star = R.V_star ∧
    R.contactVC v R.C_star R.T_star = R.VC_star ∧
    R.contactVT v R.C_star R.T_star = R.VT_star := by
  simp only [contactV, contactVC, contactVT, R.capB_star, R.capPhase_star, capVC, capVT, w]
  cases v
  · simp [capAngle, capZ, capU, capSlope, sign, R.sin_A_0, R.cos_A_0, V_star, VC_star, VT_star]
  · simp [capAngle, capZ, capU, capSlope, sign, R.sin_E_0, R.cos_E_0, R.V_star_eq,
      R.VC_star_eq, R.VT_star_eq]

theorem hasDerivAt_contact {C T : ℝ → ℝ} {a dC dT : ℝ}
    (hC : HasDerivAt C dC a) (hT : HasDerivAt T dT a)
    (hC₀ : C a = R.C_star) (hT₀ : T a = R.T_star) :
    HasDerivAt (fun t => R.contactV v (C t) (T t)) (R.VC_star * dC + R.VT_star * dT) a ∧
    HasDerivAt (fun t => R.contactVC v (C t) (T t)) (R.capCC v * dC + R.capCT v * dT) a ∧
    HasDerivAt (fun t => R.contactVT v (C t) (T t)) (R.capCT v * dC + R.capTT v * dT) a := by
  have hb := (R.hasDerivAt_capB v).comp_of_eq a hC hC₀.symm
  have hz : HasDerivAt (fun t => R.capPhase v (C t) (T t))
      (v.sign * (dT - (v.w (R.capAngle v))⁻¹ * dC)) a :=
    (hT.fun_sub hb).const_mul v.sign
  have hz₀ : R.capZ v = R.capPhase v (C a) (T a) := by rw [hC₀, hT₀, R.capPhase_star]
  have hu := (R.hasDerivAt_capU v).comp_of_eq a hz hz₀
  have hu' := (R.hasDerivAt_capSlope v).comp_of_eq a hz hz₀
  have ht := (hb.sin.const_mul v.sign).fun_mul hu'
  have hn := (hb.cos.fun_mul hu).fun_sub ht
  have hw : HasDerivAt (fun t => v.w (R.capB v (C t)))
      (v.sign * sin (R.capAngle v) * ((v.w (R.capAngle v))⁻¹ * dC)) a := by
    refine ((hb.cos.const_mul v.sign).const_sub 1).congr_deriv ?_
    rw [Function.comp_apply, hC₀, R.capB_star]
    ring
  have hd := (R.capW_pos v).ne'
  have hd₀ : v.w (R.capB v (C a)) ≠ 0 := by rwa [hC₀, R.capB_star]
  have he : v.sign ^ 2 = 1 := by cases v <;> norm_num [sign]
  refine ⟨(hb.sin.fun_mul hu).congr_deriv ?_, (hn.fun_div hw hd₀).congr_deriv ?_,
    ht.congr_deriv ?_⟩
  · obtain ⟨_, hc, ht'⟩ := R.contact_first_order v
    rw [← hc, ← ht', contactVC, contactVT, capVC, capVT]
    simp only [Function.comp_apply, hC₀, hT₀, R.capPhase_star, R.capB_star]
    field_simp
    ring
  · simp only [Function.comp_apply, hC₀, hT₀, R.capPhase_star, R.capB_star, capCC, capCT, capVC]
    field_simp
    grind only
  · simp only [Function.comp_apply, hC₀, hT₀, R.capPhase_star, R.capB_star, capCT, capTT]
    field_simp
    grind only

end ODERootData

end DelaunayDirect
