module

public import DelaunayStretch.Shape.WedgeCurvature.AngleBounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.WedgeCurvature
open Real Set
open scoped ContDiff Topology

def D (x w : ℝ) : ℝ := (1 + x ^ 2) * D₀ w + x * D₁ w

def Gx (μ ν x w : ℝ) : ℝ := x * A w + B w - μ * (μ * x + ν)

def Q (μ x w v : ℝ) : ℝ :=
  A w - μ ^ 2 + 2 * (x * deriv A w + deriv B w) * v + D x w * v ^ 2

variable {μ ν x w v : ℝ} {f : ℝ → ℝ}

private theorem hasDerivAt_G_comp (μ ν : ℝ) (hf : HasDerivAt f v x) (hs : sin (f x) ≠ 0) :
    HasDerivAt (fun t => G μ ν t (f t)) (Gx μ ν x (f x) + Gw x (f x) * v) x := by
  have ha := (hasDerivAt_A hs).differentiableAt.hasDerivAt.comp x hf
  have hb := (hasDerivAt_B hs).differentiableAt.hasDerivAt.comp x hf
  have hc := ((hasDerivAt_pow 2 x).const_add 1).div_const 2
  have hr := ((((hasDerivAt_id' x).const_mul μ).add_const ν).fun_pow 2).div_const 2
  refine (((hc.mul ha).add ((hasDerivAt_id' x).mul hb)).sub hr).congr_deriv ?_
  norm_num [Gx, Gw]
  ring

private theorem hasDerivAt_firstVariation (μ ν : ℝ) (hf : ContDiffAt ℝ 2 f x)
    (hs : sin (f x) ≠ 0) :
    HasDerivAt (fun t => Gx μ ν t (f t) + Gw t (f t) * deriv f t)
      (Q μ x (f x) (deriv f x) -
        Gw x (f x) * (-deriv (deriv f) x - 5 / 4 * deriv f x ^ 2)) x := by
  have hd := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hv := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have ha := (hasDerivAt_A hs).differentiableAt.hasDerivAt.comp x hd
  have hb := (hasDerivAt_B hs).differentiableAt.hasDerivAt.comp x hd
  have ha' := ((contDiffAt_A hs).derivWithin (m := 1) (by simp)).differentiableAt_one
  have hb' := ((contDiffAt_B hs).derivWithin (m := 1) (by simp)).differentiableAt_one
  have hi := hasDerivAt_id' x
  have hx := ((hi.mul ha).add hb).sub (((hi.const_mul μ).add_const ν).const_mul μ)
  have hc := ((hasDerivAt_pow 2 x).const_add 1).div_const 2
  have hw := (hc.mul (ha'.hasDerivAt.comp x hd)).add (hi.mul (hb'.hasDerivAt.comp x hd))
  refine (hx.add (hw.mul hv)).congr_deriv ?_
  norm_num [Q, D, D₀, D₁, Gw]
  ring

theorem variation_identities (hf : ContDiffAt ℝ 2 f x) (hs : sin (f x) ≠ 0)
    (he : ∀ᶠ t in 𝓝 x, chord t (f t) = μ * t + ν) :
    Gx μ ν x (f x) + Gw x (f x) * deriv f x = 0 ∧
    Gw x (f x) * (-deriv (deriv f) x - 5 / 4 * deriv f x ^ 2) =
      Q μ x (f x) (deriv f x) := by
  have hG : (fun t => G μ ν t (f t)) =ᶠ[𝓝 x] fun _ => 0 :=
    he.mono fun _ ht => G_eq_zero ht
  have hsin : ContinuousAt (fun t => sin (f t)) x :=
    continuous_sin.continuousAt.comp hf.continuousAt
  have h₁ : (fun t => Gx μ ν t (f t) + Gw t (f t) * deriv f t) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hG.deriv, hf.eventually (by norm_num), hsin.eventually_ne hs] with t ht hft hst
    have hd := (hft.differentiableAt (by norm_num)).hasDerivAt
    rw [(hasDerivAt_G_comp μ ν hd hst).deriv, deriv_const] at ht
    exact ht
  have h₂ := (hasDerivAt_firstVariation μ ν hf hs).congr_of_eventuallyEq h₁.symm
  exact ⟨h₁.eq_of_nhds, (sub_eq_zero.mp (h₂.unique (hasDerivAt_const _ _))).symm⟩

theorem scaled_Q (hG : G μ ν x w = 0) (hv : Gx μ ν x w + Gw x w * v = 0) :
    x ^ 2 * Q μ x w v =
      A w - ν ^ 2 + 2 * ((x ^ 2 - 1) * (deriv A w / 2)) * (x * v) + D x w * (x * v) ^ 2 := by
  unfold G at hG
  unfold Gx Gw at hv
  unfold Q
  linear_combination 2 * x * hv - 2 * hG

theorem ratio_gap (h1 : 1 ≤ x) (h3 : x ≤ 3 / 2) :
    1 / 16 ≤ 1 + x + x ^ 2 - 3 * (x ^ 2 - 1) ^ 2 := by
  have hx : 0 < x := zero_lt_one.trans_le h1
  have h := mul_nonneg (sub_nonneg.mpr h3)
    (add_nonneg (show (0 : ℝ) ≤ 47 / 8 by norm_num)
      (mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 3 * x ^ 2 + 15 / 2 * x + 29 / 4 by positivity)))
  linarith only [h]

private theorem discriminant_bound (hν : |ν| ≤ 1) (h1 : 1 ≤ x) (h3 : x ≤ 3 / 2)
    (ha : 1 < A w) (hd : 0 < D x w) (hle : (1 + x + x ^ 2) * D₀ w ≤ D x w)
    (hdet : (deriv A w / 2) ^ 2 / 3 < (A w - 1) * D₀ w) :
    ((x ^ 2 - 1) * (deriv A w / 2)) ^ 2 < (A w - ν ^ 2) * D x w := by
  have hx : 0 < x := zero_lt_one.trans_le h1
  have hratio : 3 * (x ^ 2 - 1) ^ 2 ≤ 1 + x + x ^ 2 := by linarith only [ratio_gap h1 h3]
  calc
    _ = (x ^ 2 - 1) ^ 2 * (deriv A w / 2) ^ 2 := mul_pow _ _ _
    _ ≤ (1 + x + x ^ 2) * ((deriv A w / 2) ^ 2 / 3) := by
      linarith only [mul_le_mul_of_nonneg_right hratio (sq_nonneg (deriv A w / 2))]
    _ < (1 + x + x ^ 2) * ((A w - 1) * D₀ w) := mul_lt_mul_of_pos_left hdet (by positivity)
    _ = (A w - 1) * ((1 + x + x ^ 2) * D₀ w) := by ring
    _ ≤ (A w - 1) * D x w := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((sq_le_one_iff_abs_le_one ν).2 hν) _) hd.le

private theorem quadratic_pos {a b d : ℝ} (t : ℝ) (hd : 0 < d) (h : b ^ 2 < a * d) :
    0 < a + 2 * b * t + d * t ^ 2 := by
  apply (mul_pos_iff_of_pos_left hd).mp
  linarith only [h, sq_nonneg (b + d * t)]

theorem Q_pos (hμ : |μ| ≤ 1) (hν : |ν| ≤ 1) (hx : 0 < x) (h3 : x ≤ 3 / 2)
    (hw : w ∈ Ioo (0 : ℝ) (π / 2)) (hcomp : D₀ w ≤ D₁ w)
    (hdet : (deriv A w / 2) ^ 2 / 3 < (A w - 1) * D₀ w)
    (hG : G μ ν x w = 0) (hv : Gx μ ν x w + Gw x w * v = 0) :
    0 < Q μ x w v := by
  have ha := one_lt_A hw
  have ha' := deriv_A_pos hw
  have hb' := deriv_B_pos hw
  have hd₀ : 0 < D₀ w := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hdet)
    (sub_nonneg.mpr ha.le)
  have hle : (1 + x + x ^ 2) * D₀ w ≤ D x w := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hcomp hx.le]
  have hd : 0 < D x w := lt_of_lt_of_le (by positivity) hle
  rcases le_or_gt 0 v with hv0 | hv0
  · have hc := sub_pos.mpr (((sq_le_one_iff_abs_le_one μ).2 hμ).trans_lt ha)
    unfold Q
    positivity
  apply (mul_pos_iff_of_pos_left (sq_pos_of_pos hx)).mp
  rw [scaled_Q hG hv]
  rcases le_or_gt x 1 with h1 | h1
  · have hc := sub_pos.mpr (((sq_le_one_iff_abs_le_one ν).2 hν).trans_lt ha)
    have hb : (x ^ 2 - 1) * (deriv A w / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_one₀ hx.le h1)) (by positivity)
    have ht := mul_nonpos_of_nonneg_of_nonpos hx.le hv0.le
    have hlin := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (show (0 : ℝ) ≤ 2 by norm_num) hb) ht
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc hlin) (by positivity)
  exact quadratic_pos _ hd (discriminant_bound hν h1.le h3 ha hd hle hdet)

theorem curvature_of_bounds (hμ : |μ| ≤ 1) (hν : |ν| ≤ 1) (hx : 0 < x) (h3 : x ≤ 3 / 2)
    (hw : f x ∈ Ioo (0 : ℝ) (π / 2)) (hf : ContDiffAt ℝ 2 f x)
    (he : ∀ᶠ t in 𝓝 x, chord t (f t) = μ * t + ν)
    (hcomp : D₀ (f x) ≤ D₁ (f x))
    (hdet : (deriv A (f x) / 2) ^ 2 / 3 < (A (f x) - 1) * D₀ (f x)) :
    5 / 4 * deriv f x ^ 2 < -deriv (deriv f) x := by
  obtain ⟨hv, hQ⟩ := variation_identities hf (sin_pos hw).ne' he
  have hp := Q_pos hμ hν hx h3 hw hcomp hdet (G_eq_zero he.self_of_nhds) hv
  rw [← hQ] at hp
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (Gw_pos hx hw)).mp hp)

theorem curvature (hμ : |μ| ≤ 1) (hν : |ν| ≤ 1) (hx : 0 < x) (h3 : x ≤ 3 / 2)
    (hw : f x ∈ Ioo (0 : ℝ) (π / 2)) (hf : ContDiffAt ℝ 2 f x)
    (he : ∀ᶠ t in 𝓝 x, chord t (f t) = μ * t + ν) :
    5 / 4 * deriv f x ^ 2 < -deriv (deriv f) x :=
  curvature_of_bounds hμ hν hx h3 hw hf he (D₀_le_D₁ hw) (strict_product_bound hw)

end DelaunayStretch.WedgeCurvature
