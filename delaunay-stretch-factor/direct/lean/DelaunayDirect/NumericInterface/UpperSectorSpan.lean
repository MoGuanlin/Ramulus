module

public import DelaunayDirect.NumericInterface.SectorQuotients
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set Filter

namespace SectorSpan

def X (L : ℝ) : ℝ := (1 + A L) * J L + (A L / d L) ^ 2

def Y (L : ℝ) : ℝ := A L * (K L + 1 / d L ^ 3)

def Yv (L : ℝ) : ℝ :=
  -K L * (K L + 1 / d L ^ 3) / 2 + A L * (Kv L + 3 * A L / (2 * d L ^ 4))

def chi (L : ℝ) : ℝ := √(1 - v L * X L)

def R (L : ℝ) : ℝ := (1 - chi L) / (1 + chi L)

def R_0 (L : ℝ) : ℝ := X L / (4 * (1 + chi L) ^ 2)

def H_0 (L : ℝ) : ℝ := chi L * X L / (2 * Y L)

def mu (L : ℝ) : ℝ := L * H_0 L

def muSlope (L : ℝ) : ℝ :=
  chi L - H_0 L * (1 + v L * Y L / chi L ^ 2 + 2 * v L * Yv L / Y L)

@[simp] theorem X_zero : X 0 = 4 / 3 := by norm_num [X, A, d]
@[simp] theorem Y_zero : Y 0 = 4 / 3 := by norm_num [Y, A, d]
@[simp] theorem chi_zero : chi 0 = 1 := by simp [chi, v]
@[simp] theorem R_zero : R 0 = 0 := by simp [R]
@[simp] theorem H_0_zero : H_0 0 = 1 / 2 := by norm_num [H_0]
@[simp] theorem mu_zero : mu 0 = 0 := by simp [mu]
@[simp] theorem muSlope_zero : muSlope 0 = 1 / 2 := by norm_num [muSlope, v]

variable {L : ℝ}

theorem v_lt (h : L ∈ Icc 0 0.684) : v L < 1 / 8 := by
  have hL : L / 2 < (0.35 : ℝ) := by linarith [h.2]
  exact ((sq_lt_sq₀ (div_nonneg h.1 zero_le_two) (by norm_num)).mpr hL).trans (by norm_num)

theorem half_lt_d (h : L ∈ Icc 0 0.684) : L / 2 < d L := by
  have hc : 1 - v L / 2 ≤ d L := one_sub_sq_div_two_le_cos
  linarith [v_lt h, h.2]

theorem d_pos (h : L ∈ Icc 0 0.684) : 0 < d L := (div_nonneg h.1 zero_le_two).trans_lt (half_lt_d h)

theorem d_le_A (h : L ∈ Icc 0 0.684) : d L ≤ A L := by
  apply cos_le_sinc
  rw [abs_of_nonneg (div_nonneg h.1 zero_le_two)]
  linarith [h.2, two_le_pi]

theorem A_pos (h : L ∈ Icc 0 0.684) : 0 < A L := (d_pos h).trans_le (d_le_A h)

theorem X_pos (h : L ∈ Icc 0 0.684) : 0 < X L := by
  have hj : 0 ≤ J L :=
    ite_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (sinc_le_one _)) (sq_nonneg _))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (add_pos zero_lt_one (A_pos h)).le hj)
    (sq_pos_of_pos (div_pos (A_pos h) (d_pos h)))

theorem Y_pos (h : L ∈ Icc 0 0.684) : 0 < Y L := by
  have hk : 0 ≤ K L :=
    ite_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (d_le_A h)) (sq_nonneg _))
  exact mul_pos (A_pos h) (add_pos_of_nonneg_of_pos hk (one_div_pos.mpr (pow_pos (d_pos h) 3)))

theorem v_mul_X (L : ℝ) : v L * X L = 1 - (A L ^ 2 - tan (L / 2) ^ 2) := by
  have hj : v L * J L = 1 - A L := by linarith [A_eq L]
  rw [X, mul_add, mul_left_comm, hj, tan_eq_sin_div_cos, sin_half, mul_div_assoc, mul_pow, v, d]
  ring

theorem radicand_eq (hd : d L ≠ 0) :
    1 - v L * X L = (A L / d L) ^ 2 * (d L ^ 2 - v L) := by
  rw [v_mul_X, sub_sub_cancel, tan_eq_sin_div_cos, sin_half, ← d, v]
  field_simp

theorem radicand_pos (h : L ∈ Icc 0 0.684) : 0 < 1 - v L * X L := by
  rw [radicand_eq (d_pos h).ne']
  exact mul_pos (sq_pos_of_pos (div_pos (A_pos h) (d_pos h)))
    (sub_pos.mpr (pow_lt_pow_left₀ (half_lt_d h) (div_nonneg h.1 zero_le_two) (by decide)))

theorem chi_pos (h : L ∈ Icc 0 0.684) : 0 < chi L := sqrt_pos.mpr (radicand_pos h)

theorem R_0_pos (h : L ∈ Icc 0 0.684) : 0 < R_0 L := by
  have := chi_pos h
  exact div_pos (X_pos h) (by positivity)

theorem H_0_pos (h : L ∈ Icc 0 0.684) : 0 < H_0 L :=
  div_pos (mul_pos (chi_pos h) (X_pos h)) (mul_pos two_pos (Y_pos h))

theorem chi_sq (h : L ∈ Icc 0 0.684) : chi L ^ 2 = 1 - v L * X L :=
  sq_sqrt (radicand_pos h).le

theorem R_eq (h : L ∈ Icc 0 0.684) : R L = L ^ 2 * R_0 L := by
  have hc := chi_pos h
  have hs : chi L ^ 2 = 1 - (L / 2) ^ 2 * X L := chi_sq h
  rw [R, R_0]
  field_simp
  linarith

theorem R_pos (h : L ∈ Ioc 0 0.684) : 0 < R L := by
  rw [R_eq (mem_Icc_of_Ioc h)]
  exact mul_pos (sq_pos_of_pos h.1) (R_0_pos (mem_Icc_of_Ioc h))

theorem angle_identities {b e : ℝ} (h : L ∈ Ioc 0 0.684) (hL : b - e = L)
    (hs : sin b + sin e = L) (hm : 0 ≤ cos ((b + e) / 2)) :
    sin b = L / 2 * (1 + chi L) ∧ sin e = L / 2 * (1 - chi L) ∧ R L = sin e / sin b := by
  have hc := mem_Icc_of_Ioc h
  have hd := (d_pos hc).ne'
  have ha : sin ((b + e) / 2) = L / 2 / d L := by
    rw [sin_add_sin, hL, ← d] at hs
    exact (eq_div_iff hd).mpr (by linarith)
  have hu : chi L = A L * cos ((b + e) / 2) := by
    rw [chi, Real.sqrt_eq_iff_eq_sq (radicand_pos hc).le (mul_nonneg (A_pos hc).le hm),
      radicand_eq hd, mul_pow, Real.cos_sq', ha, v]
    field_simp
  have ht := sin_sub_sin b e
  rw [hL, sin_half] at ht
  have hb : sin b = L / 2 * (1 + chi L) := by rw [hu]; linarith
  have he : sin e = L / 2 * (1 - chi L) := by linarith
  exact ⟨hb, he, by rw [hb, he, mul_div_mul_left _ _ (half_pos h.1).ne', R]⟩

theorem continuousAt_X_zero : ContinuousAt X 0 := by
  have := continuousAt_J_zero
  unfold X A d
  fun_prop (disch := norm_num)

theorem continuousAt_Y_zero : ContinuousAt Y 0 := by
  have := continuousAt_K_zero
  unfold Y A d
  fun_prop (disch := norm_num)

theorem continuousAt_chi_zero : ContinuousAt chi 0 :=
  (continuousAt_const.sub ((hasDerivAt_v 0).continuousAt.mul continuousAt_X_zero)).sqrt

theorem continuousAt_H_0_zero : ContinuousAt H_0 0 :=
  (continuousAt_chi_zero.mul continuousAt_X_zero).div (continuousAt_Y_zero.const_mul 2)
    (by norm_num)

private theorem hasDerivAt_mul_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun x => x * f x) (f 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (continuousAt_iff_punctured_nhds.mp hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hx]

theorem hasDerivAt_v_mul_X (h : L ∈ Icc 0 0.684) :
    HasDerivAt (fun x => v x * X x) (L / 2 * Y L) L := by
  rcases h.1.eq_or_lt with h₀ | h₀
  · subst L
    have hf := hasDerivAt_mul_zero (f := fun x => x / 4 * X x)
      ((continuousAt_id.div_const _).mul continuousAt_X_zero)
    rw [show (fun x => v x * X x) = (fun x => x * (x / 4 * X x)) by funext; unfold v; ring]
    simpa using hf
  have hd := (d_pos h).ne'
  have ht := (hasDerivAt_tan hd).comp L ((hasDerivAt_id' L).div_const 2)
  have hf := (((hasDerivAt_A h₀.ne').fun_pow 2).fun_sub (ht.fun_pow 2)).const_sub 1
  refine (hf.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall v_mul_X)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply, Y,
    tan_eq_sin_div_cos, sin_half]
  rw [← d]
  field_simp
  ring

theorem hasDerivAt_X (h : L ∈ Ioc 0 0.684) : HasDerivAt X (2 * (Y L - X L) / L) L := by
  have hx := (hasDerivAt_v_mul_X (mem_Icc_of_Ioc h)).fun_div (hasDerivAt_v L) (v_ne_zero h.1.ne')
  refine (hx.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [v]
    field_simp [h.1.ne']
  · filter_upwards [eventually_ne_nhds h.1.ne'] with x hx
    exact (mul_div_cancel_left₀ _ (v_ne_zero hx)).symm

theorem hasDerivAt_Y (h : L ∈ Ioc 0 0.684) : HasDerivAt Y (L / 2 * Yv L) L := by
  have hd := (d_pos (mem_Icc_of_Ioc h)).ne'
  have hi := (hasDerivAt_const L (1 : ℝ)).fun_div ((hasDerivAt_d L).fun_pow 3) (pow_ne_zero 3 hd)
  refine ((hasDerivAt_A h.1.ne').fun_mul ((hasDerivAt_K h.1.ne').fun_add hi)).congr_deriv ?_
  norm_num [Yv]
  field_simp
  ring

theorem hasDerivAt_chi (h : L ∈ Icc 0 0.684) :
    HasDerivAt chi (-L * Y L / (4 * chi L)) L := by
  refine (((hasDerivAt_v_mul_X h).const_sub 1).sqrt (radicand_pos h).ne').congr_deriv ?_
  unfold chi
  ring

theorem hasDerivAt_R (h : L ∈ Icc 0 0.684) :
    HasDerivAt R (L * Y L / (2 * chi L * (1 + chi L) ^ 2)) L := by
  have hc := chi_pos h
  have hf := hasDerivAt_chi h
  refine ((hf.const_sub 1).fun_div (hf.const_add 1) (by positivity)).congr_deriv ?_
  field_simp
  ring

theorem deriv_R_pos (h : L ∈ Ioc 0 0.684) : 0 < deriv R L := by
  have hc := mem_Icc_of_Ioc h
  rw [(hasDerivAt_R hc).deriv]
  have := chi_pos hc
  exact div_pos (mul_pos h.1 (Y_pos hc)) (by positivity)

theorem mu_eq (h : L ∈ Ioc 0 0.684) : mu L = R L / deriv R L := by
  have hc := mem_Icc_of_Ioc h
  have := chi_pos hc
  rw [mu, H_0, R_eq hc, R_0, (hasDerivAt_R hc).deriv]
  field_simp [h.1.ne', (Y_pos hc).ne']
  norm_num

theorem hasDerivAt_mu (h : L ∈ Icc 0 0.684) : HasDerivAt mu (muSlope L) L := by
  rcases h.1.eq_or_lt with h₀ | h₀
  · subst L
    rw [muSlope_zero, ← H_0_zero]
    exact hasDerivAt_mul_zero continuousAt_H_0_zero
  have hc := (chi_pos h).ne'
  have hy := (Y_pos h).ne'
  have hh := ((hasDerivAt_chi h).fun_mul (hasDerivAt_X ⟨h₀, h.2⟩)).fun_div
    ((hasDerivAt_Y ⟨h₀, h.2⟩).const_mul 2) (mul_ne_zero two_ne_zero hy)
  refine ((hasDerivAt_id' L).fun_mul hh).congr_deriv ?_
  rw [muSlope, H_0, v]
  field_simp
  ring

end SectorSpan

structure UpperSectorSpanCert : Prop where
  muSlope_bounds : ∀ L ∈ Icc 0 0.684, SectorSpan.muSlope L ∈ Ioo 0.28 0.51

namespace UpperSectorSpanCert

open SectorSpan

variable (H : UpperSectorSpanCert)
include H

theorem deriv_mu_bounds {L : ℝ} (h : L ∈ Icc 0 0.684) : deriv mu L ∈ Ioo 0.28 0.51 := by
  rw [(hasDerivAt_mu h).deriv]
  exact H.muSlope_bounds L h

theorem strictMonoOn_mu : StrictMonoOn mu (Icc 0 0.684) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ h => (hasDerivAt_mu h).continuousAt.continuousWithinAt)
    (fun _ h => lt_trans (by norm_num) (H.deriv_mu_bounds (interior_subset h)).1)

end UpperSectorSpanCert

end DelaunayDirect
