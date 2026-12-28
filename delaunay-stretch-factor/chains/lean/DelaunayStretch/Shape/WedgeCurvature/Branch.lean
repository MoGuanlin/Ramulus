module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.WedgeCurvature
open Real Set
open scoped ContDiff Topology

def chord (x w : ℝ) : ℝ := w / sin w * √(1 + x ^ 2 - 2 * x * cos w)

def A (w : ℝ) : ℝ := (w / sin w) ^ 2
def B (w : ℝ) : ℝ := -A w * cos w

def D₀ (w : ℝ) : ℝ := (deriv (deriv A) w - 5 / 4 * deriv A w) / 2
def D₁ (w : ℝ) : ℝ := deriv (deriv B) w - 5 / 4 * deriv B w

def G (μ ν x w : ℝ) : ℝ :=
  (1 + x ^ 2) / 2 * A w + x * B w - (μ * x + ν) ^ 2 / 2

def Gw (x w : ℝ) : ℝ := (1 + x ^ 2) / 2 * deriv A w + x * deriv B w

variable {μ ν x w : ℝ}

theorem sin_pos (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : 0 < sin w :=
  sin_pos_of_pos_of_lt_pi hw.1 (hw.2.trans (half_lt_self pi_pos))

theorem radicand_eq (x w : ℝ) :
    1 + x ^ 2 - 2 * x * cos w = (x - cos w) ^ 2 + sin w ^ 2 := by
  linear_combination -(sin_sq_add_cos_sq w)

theorem chord_pos (x : ℝ) (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : 0 < chord x w := by
  rw [chord, radicand_eq]
  exact mul_pos (div_pos hw.1 (sin_pos hw))
    (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (sin_pos hw))))

theorem two_mul_G (μ ν x w : ℝ) :
    2 * G μ ν x w = chord x w ^ 2 - (μ * x + ν) ^ 2 := by
  have hr : 0 ≤ 1 + x ^ 2 - 2 * x * cos w := by rw [radicand_eq]; positivity
  rw [chord, mul_pow, sq_sqrt hr]
  unfold G B A
  ring

theorem G_eq_zero (he : chord x w = μ * x + ν) : G μ ν x w = 0 := by
  have h := two_mul_G μ ν x w
  rw [he, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem one_lt_A (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : 1 < A w :=
  one_lt_pow₀ ((one_lt_div (sin_pos hw)).2 (sin_lt hw.1)) two_ne_zero

theorem contDiffAt_A (hs : sin w ≠ 0) : ContDiffAt ℝ ω A w :=
  (contDiffAt_id.div contDiff_sin.contDiffAt hs).pow 2

theorem contDiffAt_B (hs : sin w ≠ 0) : ContDiffAt ℝ ω B w :=
  (contDiffAt_A hs).neg.mul contDiff_cos.contDiffAt

theorem hasDerivAt_A (hs : sin w ≠ 0) :
    HasDerivAt A (2 * w * (sin w - w * cos w) / sin w ^ 3) w := by
  refine (((hasDerivAt_id' w).div (hasDerivAt_sin w) hs).pow 2).congr_deriv ?_
  norm_num
  field_simp

theorem hasDerivAt_B (hs : sin w ≠ 0) :
    HasDerivAt B (w * (w * (1 + cos w ^ 2) - 2 * sin w * cos w) / sin w ^ 3) w := by
  refine ((hasDerivAt_A hs).neg.mul (hasDerivAt_cos w)).congr_deriv ?_
  simp only [Pi.neg_apply, A]
  field_simp
  linear_combination w ^ 2 * (sin_sq_add_cos_sq w)

theorem deriv_A_pos (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : 0 < deriv A w := by
  have hs := sin_pos hw
  have hc : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith [hw.1, pi_pos], hw.2⟩
  have ht := lt_tan hw.1 hw.2
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  rw [(hasDerivAt_A hs.ne').deriv]
  exact div_pos (mul_pos (mul_pos zero_lt_two hw.1) (sub_pos.mpr ht)) (pow_pos hs _)

theorem deriv_B_pos (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : 0 < deriv B w := by
  have hs := sin_pos hw
  rw [(hasDerivAt_B hs.ne').deriv]
  refine div_pos (mul_pos hw.1 ?_) (pow_pos hs _)
  have h := mul_pos (sub_pos.mpr (sin_lt hw.1)) (show 0 < 1 + cos w ^ 2 by positivity)
  linarith only [h, mul_nonneg hs.le (sq_nonneg (1 - cos w))]

theorem hasDerivAt_G_right (μ ν x : ℝ) (hs : sin w ≠ 0) :
    HasDerivAt (G μ ν x) (Gw x w) w :=
  (((hasDerivAt_A hs).differentiableAt.hasDerivAt.const_mul ((1 + x ^ 2) / 2)).add
    ((hasDerivAt_B hs).differentiableAt.hasDerivAt.const_mul x)).sub_const ((μ * x + ν) ^ 2 / 2)

theorem Gw_pos (hx : 0 < x) (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Gw x w :=
  add_pos (mul_pos (by positivity) (deriv_A_pos hw)) (mul_pos hx (deriv_B_pos hw))

private theorem invertible_right {F : ℝ × ℝ → ℝ} {d : ℝ}
    (hF : DifferentiableAt ℝ F (x, w)) (hd : HasDerivAt (fun u => F (x, u)) d w)
    (hne : d ≠ 0) :
    (fderiv ℝ F (x, w) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
  have h := hF.hasFDerivAt.comp w (hasFDerivAt_prodMk_right x w)
  rw [h.unique hd.hasFDerivAt]
  refine .of_inverse (g := .toSpanSingleton ℝ d⁻¹) ?_ ?_ <;>
    ext <;> simp [hne]

theorem exists_branch (hx : 0 < x) (hw : w ∈ Ioo (0 : ℝ) (π / 2))
    (he : chord x w = μ * x + ν) :
    ∃ f : ℝ → ℝ, f x = w ∧ ContDiffAt ℝ ω f x ∧
      ∀ᶠ t in 𝓝 x, f t ∈ Ioo (0 : ℝ) (π / 2) ∧ chord t (f t) = μ * t + ν := by
  have hs := (sin_pos hw).ne'
  let F : ℝ × ℝ → ℝ := Function.uncurry (G μ ν)
  have hF : ContDiffAt ℝ ω F (x, w) := by
    unfold F Function.uncurry G B A
    fun_prop (disch := exact hs)
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := invertible_right (hF.differentiableAt hn) (hasDerivAt_G_right μ ν x hs)
    (Gw_pos hx hw).ne'
  let f := hF.implicitFunction hn hi
  have hfx : f x = w := hF.implicitFunction_apply_self hn hi
  have hf : ContDiffAt ℝ ω f x := hF.contDiffAt_implicitFunction hn hi
  refine ⟨f, hfx, hf, ?_⟩
  have hmem := hf.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hfx.symm ▸ hw))
  have hp : 0 < μ * x + ν := he ▸ chord_pos x hw
  have hc : ContinuousAt (fun t => μ * t + ν) x := by fun_prop
  filter_upwards [hF.eventually_apply_implicitFunction hn hi, hmem,
    hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp)] with t ht htw htp
  change G μ ν t (f t) = G μ ν x w at ht
  rw [G_eq_zero he] at ht
  refine ⟨htw, (sq_eq_sq₀ (chord_pos t htw).le (le_of_lt htp)).mp ?_⟩
  rw [← sub_eq_zero, ← two_mul_G, ht, mul_zero]

end DelaunayStretch.WedgeCurvature
