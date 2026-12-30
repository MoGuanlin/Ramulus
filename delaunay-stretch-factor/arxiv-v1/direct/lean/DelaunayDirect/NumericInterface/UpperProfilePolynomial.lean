module

public import DelaunayDirect.NumericInterface.UpperSectorCombined
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData)

def profileD : ℝ :=
  (R.U_star * cos (-R.D) + R.U_star * R.sigma_0 * (1 - R.sigma_0 ^ 2) * sin (-R.D) -
    R.sigma_0) / ODE.c R.sigma_0 ^ 3 / (R.U_star * R.D)

def profileH : ℝ := R.U_star * sin R.D

def profileLine (t : ℝ) : ℝ := R.profileH * (1 + t) - 1

theorem profileD_eq_combinedRho : R.profileD = R.combinedRho (-R.D) := by
  rw [R.combinedRho_eq_rho (left_mem_Icc.mpr R.p_mem.1), rho, slope, ODE.slope, ODE.Fx,
    R.initial, profileD, cos_neg, R.cos_D]
  ring

theorem gSlope_initial : R.gSlope (-R.D) = (1 + R.profileD) * R.U_star * R.D := by
  rw [gSlope, R.profileD_eq_combinedRho, R.combinedRho_eq_rho (left_mem_Icc.mpr R.p_mem.1),
    rho, cos_neg, R.cos_D]
  field_simp [R.price_pos.ne', R.D_mem.1.ne']
  ring

theorem profileLine_eq_initial (t : ℝ) :
    R.profileLine t = R.combinedF (-R.D) - t * R.U_star * sin (-R.D) := by
  rw [R.combinedF_eq_f (left_mem_Icc.mpr R.p_mem.1), R.f_initial, sin_neg,
    profileLine, profileH]
  ring

def profileP (t : ℝ) : ℝ :=
  (R.profileH - 1) / R.profileD ^ 2 + 0.165 * t + 0.078 * t ^ 2 + 0.065 * t ^ 3 +
    0.16 * t ^ 4 + 0.20 * t ^ 5

def profilePSlope (t : ℝ) : ℝ := 0.165 + 0.156 * t + 0.195 * t ^ 2 + 0.64 * t ^ 3 + t ^ 4

def profilePSecond (t : ℝ) : ℝ := 0.156 + 0.39 * t + 1.92 * t ^ 2 + 4 * t ^ 3

def profilePCoeffs : Fin 6 → ℝ :=
  ![(R.profileH - 1) / R.profileD ^ 2, 0.165, 0.078, 0.065, 0.16, 0.20]

theorem profileP_eq_sum (t : ℝ) :
    R.profileP t = ∑ i : Fin 6, R.profilePCoeffs i * t ^ (i : ℕ) := by
  simp [Fin.sum_univ_six, profilePCoeffs, profileP]

def profilePoly (t : ℝ) : ℝ := R.profileLine t - (R.profileD - t) ^ 2 * R.profileP t

def profilePolySlope (t : ℝ) : ℝ :=
  R.profileH + 2 * (R.profileD - t) * R.profileP t - (R.profileD - t) ^ 2 * profilePSlope t

def profilePolySecond (t : ℝ) : ℝ :=
  -2 * R.profileP t + 4 * (R.profileD - t) * profilePSlope t -
    (R.profileD - t) ^ 2 * profilePSecond t

theorem hasDerivAt_profileLine (t : ℝ) : HasDerivAt R.profileLine R.profileH t :=
  ((((hasDerivAt_id' t).const_add 1).const_mul R.profileH).sub_const 1).congr_deriv (mul_one _)

theorem hasDerivAt_profileP (t : ℝ) : HasDerivAt R.profileP (profilePSlope t) t := by
  have h := hasDerivAt_id' t
  have h₁ := (h.const_mul 0.165).const_add ((R.profileH - 1) / R.profileD ^ 2)
  have h₂ := h₁.fun_add ((h.fun_pow 2).const_mul 0.078)
  have h₃ := h₂.fun_add ((h.fun_pow 3).const_mul 0.065)
  have h₄ := h₃.fun_add ((h.fun_pow 4).const_mul 0.16)
  refine (h₄.fun_add ((h.fun_pow 5).const_mul 0.20)).congr_deriv ?_
  norm_num [profilePSlope]
  ring

theorem hasDerivAt_profilePSlope (t : ℝ) : HasDerivAt profilePSlope (profilePSecond t) t := by
  have h := hasDerivAt_id' t
  have h₁ := (h.const_mul 0.156).const_add 0.165
  have h₂ := h₁.fun_add ((h.fun_pow 2).const_mul 0.195)
  have h₃ := h₂.fun_add ((h.fun_pow 3).const_mul 0.64)
  refine (h₃.fun_add (h.fun_pow 4)).congr_deriv ?_
  norm_num [profilePSecond]
  ring

theorem hasDerivAt_profilePoly (t : ℝ) :
    HasDerivAt R.profilePoly (R.profilePolySlope t) t := by
  have hr := (hasDerivAt_id' t).const_sub R.profileD
  refine ((R.hasDerivAt_profileLine t).fun_sub
    ((hr.fun_pow 2).fun_mul (R.hasDerivAt_profileP t))).congr_deriv ?_
  norm_num [profilePolySlope]
  ring

theorem hasDerivAt_profilePolySlope (t : ℝ) :
    HasDerivAt R.profilePolySlope (R.profilePolySecond t) t := by
  have hr := (hasDerivAt_id' t).const_sub R.profileD
  have h := ((hr.const_mul 2).fun_mul (R.hasDerivAt_profileP t)).const_add R.profileH
  refine (h.fun_sub ((hr.fun_pow 2).fun_mul (hasDerivAt_profilePSlope t))).congr_deriv ?_
  norm_num [profilePolySecond]
  ring

theorem deriv_profilePoly : deriv R.profilePoly = R.profilePolySlope :=
  funext fun t => (R.hasDerivAt_profilePoly t).deriv

theorem profilePoly_d : R.profilePoly R.profileD = R.profileLine R.profileD := by
  simp [profilePoly]

theorem profilePolySlope_d : R.profilePolySlope R.profileD = R.profileH := by
  simp [profilePolySlope]

end ODERootData

theorem UpperSectorSpanCert.combinedG_D (S : UpperSectorSpanCert) {R : ODERootData}
    (H : UpperSectorTraceCert R) (T : UpperTraceCert R) :
    R.combinedG R.D = 2 + 2 * R.profileH := by
  rw [ODERootData.combinedG, S.combinedJ_D H T, add_zero, ODERootData.profileH, mul_assoc]

structure UpperProfilePolynomialCert (R : ODERootData) : Prop where
  d_bounds : R.profileD ∈ Ioo 0.636 0.637
  H_bounds : R.profileH ∈ Ioo 1.07 1.074
  line_gap : 0.33 * (1 - R.profileD) < R.profileLine R.profileD - R.profileD

namespace ODERootData

variable (R : ODERootData)

private theorem profileH_mem : R.profileH ∈ Icc 1.073399 1.073401 := by
  have h := sin_sq_add_cos_sq R.D
  rw [R.cos_D] at h
  have hd : 0.7390851 ^ 2 ≤ R.D ^ 2 ∧ R.D ^ 2 ≤ 0.7390852 ^ 2 :=
    ⟨pow_le_pow_left₀ (by norm_num) (by linarith [R.D_bracket.1]) _,
      pow_le_pow_left₀ R.D_mem.1.le (by linarith [R.D_bracket.2]) _⟩
  have hs : 0 ≤ sin R.D := by linarith [R.sin_D_bounds.1]
  have hlo : 0.6736119 ≤ sin R.D := (sq_le_sq₀ (by norm_num) hs).mp (by linarith)
  have hhi : sin R.D ≤ 0.6736121 := (sq_le_sq₀ hs (by norm_num)).mp (by linarith)
  have hu : 1.5934986 ≤ R.U_star ∧ R.U_star ≤ 1.5934987 := by
    constructor <;> linarith [R.price_bracket]
  exact ⟨le_trans (by norm_num) (mul_le_mul hu.1 hlo (by norm_num) R.price_pos.le),
    le_trans (mul_le_mul hu.2 hhi hs (by norm_num)) (by norm_num)⟩

private theorem profileD_mem : R.profileD ∈ Icc 0.6366 0.6367 := by
  have hy := abs_le.mp R.box.2.1
  have hy₀ : 0.8768369 ≤ R.sigma_0 := by linarith
  have hy₁ : R.sigma_0 ≤ 0.876837 := by linarith
  have hy' := (abs_of_pos R.sigma_0_mem.1).trans_lt R.sigma_0_mem.2
  have hc := ODE.c_pos hy'
  have hc₀ : 0.4807877 ≤ ODE.c R.sigma_0 := by
    rw [← sq_le_sq₀ (by norm_num) hc.le, ODE.c_sq hy']
    linarith [pow_le_pow_left₀ R.sigma_0_mem.1.le hy₁ 2]
  have hc₁ : ODE.c R.sigma_0 ≤ 0.480788 := by
    rw [← sq_le_sq₀ hc.le (by norm_num), ODE.c_sq hy']
    linarith [pow_le_pow_left₀ (by norm_num) hy₀ 2]
  have hu₀ : 1.177731 ≤ R.U_star * R.D :=
    le_trans (by norm_num) (mul_le_mul R.price_bracket.1.le R.D_bracket.1.le
      (by norm_num) R.price_pos.le)
  have hu₁ : R.U_star * R.D ≤ 1.177732 :=
    le_trans (mul_le_mul R.price_bracket.2.le R.D_bracket.2.le R.D_mem.1.le
      (by norm_num)) (by norm_num)
  have he : R.profileD = (R.U_star * R.D - R.profileH * R.sigma_0 * ODE.c R.sigma_0 ^ 2 -
      R.sigma_0) / (ODE.c R.sigma_0 ^ 3 * (R.U_star * R.D)) := by
    rw [profileD, profileH, cos_neg, R.cos_D, sin_neg, ODE.c_sq hy', div_div]
    ring
  have hpos := mul_pos (pow_pos hc 3) (mul_pos R.price_pos R.D_mem.1)
  obtain ⟨hh₀, hh₁⟩ := R.profileH_mem
  have hh : 0 ≤ R.profileH := by linarith
  have hypos := R.sigma_0_mem.1
  rw [he, mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · calc
      _ ≤ (0.6366 : ℝ) * (0.480788 ^ 3 * 1.177732) := by gcongr
      _ ≤ (1.177731 : ℝ) - 1.073401 * 0.876837 * 0.480788 ^ 2 - 0.876837 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (1.177732 : ℝ) - 1.073399 * 0.8768369 * 0.4807877 ^ 2 - 0.8768369 := by gcongr
      _ ≤ (0.6367 : ℝ) * (0.4807877 ^ 3 * 1.177731) := by norm_num
      _ ≤ _ := by gcongr

theorem profileD_pos : 0 < R.profileD := lt_of_lt_of_le (by norm_num) R.profileD_mem.1

theorem profileD_lt_one : R.profileD < 1 := lt_of_le_of_lt R.profileD_mem.2 (by norm_num)

theorem profilePoly_zero : R.profilePoly 0 = 0 := by
  simp [profilePoly, profileLine, profileP, mul_div_cancel₀ _ (pow_ne_zero 2 R.profileD_pos.ne')]

private theorem profilePolySlope_zero_mem : R.profilePolySlope 0 ∈ Ioo 1.237 1.238 := by
  obtain ⟨hd₀, hd₁⟩ := R.profileD_mem
  obtain ⟨hh₀, hh₁⟩ := R.profileH_mem
  have hlo : 0.11528 ≤ (R.profileH - 1) / R.profileD :=
    (le_div_iff₀ R.profileD_pos).mpr (by linarith)
  have hhi : (R.profileH - 1) / R.profileD ≤ 0.11531 :=
    (div_le_iff₀ R.profileD_pos).mpr (by linarith)
  have he : R.profilePolySlope 0 =
      R.profileH + 2 * ((R.profileH - 1) / R.profileD) - R.profileD ^ 2 * 0.165 := by
    simp [profilePolySlope, profileP, profilePSlope]
    field_simp [R.profileD_pos.ne']
  rw [he]
  exact ⟨by linarith [pow_le_pow_left₀ R.profileD_pos.le hd₁ 2],
    by linarith [pow_le_pow_left₀ (by norm_num) hd₀ 2]⟩

theorem profilePolySecond_lt {t : ℝ} (ht : 0 ≤ t) : R.profilePolySecond t < -0.003 := by
  obtain ⟨hd₀, hd₁⟩ := R.profileD_mem
  have hsq := pow_le_pow_left₀ (by norm_num) hd₀ 2
  have hp : 0.181 < (R.profileH - 1) / R.profileD ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos R.profileD_pos)]
    linarith [R.profileH_mem.1, pow_le_pow_left₀ R.profileD_pos.le hd₁ 2]
  have h₀ : 0.003 < 2 * ((R.profileH - 1) / R.profileD ^ 2) - 0.66 * R.profileD +
      0.156 * R.profileD ^ 2 := by linarith
  have h₁ : 0 ≤ 0.91 - 0.936 * R.profileD + 0.39 * R.profileD ^ 2 := by linarith
  have h₂ : 0 ≤ 0.616 - 1.56 * R.profileD + 1.92 * R.profileD ^ 2 := by linarith
  have h₃ : 0 ≤ 2.58 - 6.4 * R.profileD + 4 * R.profileD ^ 2 := by linarith
  have h₄ : 0 ≤ 8 - 12 * R.profileD := by linarith
  unfold profilePolySecond profileP profilePSlope profilePSecond
  linarith only [h₀, mul_nonneg h₁ ht, mul_nonneg h₂ (sq_nonneg t),
    mul_nonneg h₃ (pow_nonneg ht 3), mul_nonneg h₄ (pow_nonneg ht 4), pow_nonneg ht 5,
    mul_nonneg ht (sq_nonneg (t ^ 2 - 0.2 * t - 0.1))]

theorem strictAntiOn_profilePolySlope : StrictAntiOn R.profilePolySlope (Icc 0 R.profileD) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ => (R.hasDerivAt_profilePolySlope t).continuousAt.continuousWithinAt)
  intro t ht
  rw [(R.hasDerivAt_profilePolySlope t).deriv]
  exact (R.profilePolySecond_lt (interior_subset ht).1).trans (by norm_num)

theorem profilePolySlope_bounds {t : ℝ} (ht : t ∈ Icc 0 R.profileD) :
    R.profilePolySlope t ∈ Ioo 1.07 1.238 := by
  have h := R.strictAntiOn_profilePolySlope.antitoneOn
  have hlo := h ht (right_mem_Icc.mpr R.profileD_pos.le) ht.2
  rw [R.profilePolySlope_d] at hlo
  exact ⟨lt_of_lt_of_le (by linarith [R.profileH_mem.1]) hlo,
    (h (left_mem_Icc.mpr R.profileD_pos.le) ht ht.1).trans_lt R.profilePolySlope_zero_mem.2⟩

theorem upperProfilePolynomialCert : UpperProfilePolynomialCert R where
  d_bounds := ⟨by linarith [R.profileD_mem.1], by linarith [R.profileD_mem.2]⟩
  H_bounds := ⟨by linarith [R.profileH_mem.1], by linarith [R.profileH_mem.2]⟩
  line_gap := by
    have h := mul_le_mul_of_nonneg_right R.profileH_mem.1 (add_pos one_pos R.profileD_pos).le
    rw [profileLine]
    linarith [R.profileD_mem.1]

variable {t u : ℝ}

theorem strictMonoOn_profileP : StrictMonoOn R.profileP (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (R.hasDerivAt_profileP x).continuousAt.continuousWithinAt)
  intro x hx
  have hx₀ : 0 ≤ x := interior_subset hx
  rw [(R.hasDerivAt_profileP x).deriv, profilePSlope]
  positivity

theorem profilePCoeffs_pos (i : Fin 6) : 0 < R.profilePCoeffs i := by
  have hh : 1 < R.profileH := by linarith [R.upperProfilePolynomialCert.H_bounds.1]
  have h₀ := div_pos (sub_pos.mpr hh) (sq_pos_of_pos R.profileD_pos)
  fin_cases i <;> first | exact h₀ | norm_num [profilePCoeffs]

theorem profileP_pos (ht : 0 ≤ t) : 0 < R.profileP t := by
  have h₀ : 0 < R.profileP 0 := by
    simpa [profileP, profilePCoeffs] using R.profilePCoeffs_pos 0
  exact h₀.trans_le (R.strictMonoOn_profileP.monotoneOn (mem_Ici.mpr le_rfl) ht ht)

theorem profilePoly_le_line (ht : 0 ≤ t) : R.profilePoly t ≤ R.profileLine t :=
  sub_le_self _ (mul_nonneg (sq_nonneg _) (R.profileP_pos ht).le)

theorem strictConcaveOn_profilePoly : StrictConcaveOn ℝ (Icc 0 R.profileD) R.profilePoly := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
    (fun x _ => (R.hasDerivAt_profilePoly x).continuousAt.continuousWithinAt)
  rw [R.deriv_profilePoly]
  exact R.strictAntiOn_profilePolySlope.mono interior_subset

theorem abs_profilePolySlope_lt_price (ht : t ∈ Icc 0 R.profileD) :
    |R.profilePolySlope t| < R.U_star := by
  rw [abs_lt]
  obtain ⟨hl, hu⟩ := R.profilePolySlope_bounds ht
  constructor <;> linarith [R.price_bracket.1]

theorem profilePoly_secant_bounds (hu : 0 ≤ u) (hut : u < t) (ht : t ≤ R.profileD) :
    R.profilePoly t - R.profilePoly u ∈ Ioo (1.07 * (t - u)) (1.238 * (t - u)) := by
  obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope R.profilePoly R.profilePolySlope hut
    (fun x _ => (R.hasDerivAt_profilePoly x).continuousAt.continuousWithinAt)
    (fun x _ => R.hasDerivAt_profilePoly x)
  have h := R.profilePolySlope_bounds (t := v) ⟨hu.trans hv.1.le, hv.2.le.trans ht⟩
  rwa [he, mem_Ioo, lt_div_iff₀ (sub_pos.mpr hut), div_lt_iff₀ (sub_pos.mpr hut)] at h

theorem profilePoly_bounds (ht : t ∈ Icc 0 R.profileD) :
    t ≤ R.profilePoly t ∧ R.profilePoly t ≤ 1.238 * t ∧
      R.profilePoly t - t ≤ 0.074 * (1 + t) := by
  rcases ht.1.eq_or_lt with he | hp
  · norm_num [← he, R.profilePoly_zero]
  obtain ⟨hl, hu⟩ := R.profilePoly_secant_bounds le_rfl hp ht.2
  have h := R.profilePoly_le_line ht.1
  rw [profileLine] at h
  have hh := mul_le_mul_of_nonneg_right R.upperProfilePolynomialCert.H_bounds.2.le
    (add_nonneg zero_le_one ht.1)
  exact ⟨by linarith [R.profilePoly_zero], by linarith [R.profilePoly_zero], by linarith⟩

end ODERootData

end DelaunayDirect
