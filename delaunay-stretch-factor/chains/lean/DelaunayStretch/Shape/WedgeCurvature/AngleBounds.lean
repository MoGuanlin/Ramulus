module

public import DelaunayStretch.Shape.WedgeCurvature.Branch
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.WedgeCurvature
open Real Set
open scoped Topology

variable {w : ℝ}

private theorem cos_pos (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : 0 < cos w :=
  cos_pos_of_mem_Ioo ⟨by linarith [hw.1, pi_pos], hw.2⟩

private theorem sin_sub_pos (hw : w ∈ Ioo (0 : ℝ) (π / 2)) :
    0 < sin w - w * cos w := by
  have ht := lt_tan hw.1 hw.2
  rwa [tan_eq_sin_div_cos, lt_div_iff₀ (cos_pos hw), ← sub_pos] at ht

private theorem angle_bound (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : 5 / 4 * w < 2 := by
  linarith only [hw.2, pi_lt_d2]

private theorem nonneg_from_zero (hw : w ∈ Ioo (0 : ℝ) (π / 2)) (f : ℝ → ℝ)
    (h0 : f 0 = 0) (hf : Continuous f)
    (hd : ∀ x ∈ Ioo (0 : ℝ) (π / 2), ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    0 ≤ f w := by
  have h : ∀ x ∈ Ioo 0 w, ∃ d, HasDerivAt f d x ∧ 0 ≤ d :=
    fun x hx => hd x ⟨hx.1, hx.2.trans hw.2⟩
  have hdiff : DifferentiableOn ℝ f (Ioo 0 w) := by
    intro x hx
    obtain ⟨_, h', _⟩ := h x hx
    exact h'.differentiableAt.differentiableWithinAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f hw.1 hf.continuousOn hdiff
  obtain ⟨d, h', hd'⟩ := h x hx
  rw [h'.deriv, h0, sub_zero, sub_zero, eq_div_iff hw.1.ne'] at he
  exact he ▸ mul_nonneg hd' hw.1.le

private theorem cusa (hw : w ∈ Ioo (0 : ℝ) (π / 2)) :
    3 * sin w ≤ w * (2 + cos w) := by
  apply sub_nonneg.mp
  refine nonneg_from_zero hw (fun x => x * (2 + cos x) - 3 * sin x)
    (by simp) (by fun_prop) ?_
  intro x hx
  refine ⟨_, ((hasDerivAt_id' x).mul ((hasDerivAt_cos x).const_add 2)).sub
    ((hasDerivAt_sin x).const_mul 3), ?_⟩
  have h : 0 ≤ 2 - 2 * cos x - x * sin x := by
    refine nonneg_from_zero hx (fun t => 2 - 2 * cos t - t * sin t)
      (by simp) (by fun_prop) ?_
    intro t ht
    refine ⟨_, (((hasDerivAt_cos t).const_mul 2).const_sub 2).sub
      ((hasDerivAt_id' t).mul (hasDerivAt_sin t)), ?_⟩
    linarith only [sin_sub_pos ht]
  linarith only [h]

private theorem ratio_lower (hw : w ∈ Ioo (0 : ℝ) (π / 2)) :
    3 ≤ w / sin w * (2 + cos w) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sin_pos hw)]
  exact cusa hw

private theorem ratio_upper (hw : w ∈ Ioo (0 : ℝ) (π / 2)) :
    3 * (1 + cos w) * (w / sin w) ≤ 5 + cos w := by
  rw [← mul_div_assoc, div_le_iff₀ (sin_pos hw)]
  apply sub_nonneg.mp
  refine nonneg_from_zero hw (fun x => (5 + cos x) * sin x - 3 * (1 + cos x) * x)
    (by simp) (by fun_prop) ?_
  intro x hx
  have hc := cos_pos hx
  have hs := sin_pos hx
  have hd := (((hasDerivAt_cos x).const_add 5).mul (hasDerivAt_sin x)).sub
    ((((hasDerivAt_cos x).const_add 1).const_mul 3).mul (hasDerivAt_id' x))
  refine ⟨_, hd, ?_⟩
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2 + cos x by positivity)
  have h := mul_nonneg (sq_nonneg (1 - cos x)) (show 0 ≤ 1 + 2 * cos x by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left (cusa hx) hs.le,
    sin_sq_add_cos_sq x, congrArg (cos x * ·) (sin_sq_add_cos_sq x)]

private def K (w : ℝ) : ℝ := 1 - w / sin w * cos w

private theorem K_le_A_sub_one (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : K w ≤ A w - 1 := by
  have hc := cos_pos hw
  have ht := div_pos hw.1 (sin_pos hw)
  apply le_of_mul_le_mul_left _ (show 0 < (2 + cos w) ^ 2 by positivity)
  have h := mul_nonneg (sub_nonneg.mpr (ratio_lower hw))
    (show 0 ≤ w / sin w * (2 + cos w) + 3 + cos w * (2 + cos w) by positivity)
  unfold K A
  linarith only [h, sq_nonneg (1 - cos w)]

private theorem quartic_le_K (hw : w ∈ Ioo (0 : ℝ) (π / 2)) :
    w ^ 2 / 3 + w ^ 4 / 45 ≤ K w := by
  have h₂ (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (π / 2)) :
      0 ≤ sin x - x * cos x - x ^ 2 / 3 * sin x := by
    refine nonneg_from_zero hx (fun t => sin t - t * cos t - t ^ 2 / 3 * sin t)
      (by simp) (by fun_prop) ?_
    intro t ht
    have hd := (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))
    refine ⟨_, hd.sub (((hasDerivAt_pow 2 t).div_const 3).mul (hasDerivAt_sin t)), ?_⟩
    norm_num
    linarith only [mul_pos ht.1 (sin_sub_pos ht)]
  unfold K
  rw [div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ (sin_pos hw)]
  apply sub_nonneg.mp
  refine nonneg_from_zero hw (fun x => (1 - (x ^ 2 / 3 + x ^ 4 / 45)) * sin x - x * cos x)
    (by simp) (by fun_prop) ?_
  intro x hx
  have hd := ((hasDerivAt_pow 2 x).div_const 3).add ((hasDerivAt_pow 4 x).div_const 45)
  refine ⟨_, ((hd.const_sub 1).mul (hasDerivAt_sin x)).sub
    ((hasDerivAt_id' x).mul (hasDerivAt_cos x)), ?_⟩
  norm_num
  linarith only [mul_nonneg hx.1.le (h₂ x hx), mul_pos (pow_pos hx.1 3) (sin_sub_pos hx)]

private theorem deriv_A_eq (hs : sin w ≠ 0) :
    deriv A w = 2 * w * K w / sin w ^ 2 := by
  rw [(hasDerivAt_A hs).deriv, K]
  field_simp

private theorem hasDerivAt_deriv_A (hs : sin w ≠ 0) :
    HasDerivAt (deriv A) (2 * (2 * K w ^ 2 + A w - 1) / sin w ^ 2) w := by
  have he : deriv A =ᶠ[𝓝 w] fun x => 2 * x * (sin x - x * cos x) / sin x ^ 3 := by
    filter_upwards [continuous_sin.continuousAt.eventually_ne hs] with x hx
    exact (hasDerivAt_A hx).deriv
  have hn := ((hasDerivAt_id' w).const_mul 2).mul
    ((hasDerivAt_sin w).sub ((hasDerivAt_id' w).mul (hasDerivAt_cos w)))
  have hd := hn.div ((hasDerivAt_sin w).fun_pow 3) (pow_ne_zero 3 hs)
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  norm_num [K, A]
  field_simp
  linear_combination w ^ 2 * (sin_sq_add_cos_sq w)

private theorem deriv_B_eq (hs : sin w ≠ 0) :
    deriv B w = A w * sin w - deriv A w * cos w := by
  have hb := (hasDerivAt_A hs).differentiableAt.hasDerivAt.neg.mul (hasDerivAt_cos w)
  change deriv (-A * cos) w = _
  rw [hb.deriv]
  simp only [Pi.neg_apply]
  ring

private theorem deriv2_B_eq (hs : sin w ≠ 0) :
    deriv (deriv B) w = 2 * deriv A w * sin w + A w * cos w - deriv (deriv A) w * cos w := by
  have he : deriv B =ᶠ[𝓝 w] fun x => A x * sin x - deriv A x * cos x := by
    filter_upwards [continuous_sin.continuousAt.eventually_ne hs] with x hx
    exact deriv_B_eq hx
  have ha := (hasDerivAt_A hs).differentiableAt.hasDerivAt
  have ha' := (hasDerivAt_deriv_A hs).differentiableAt.hasDerivAt
  have hd := (ha.mul (hasDerivAt_sin w)).sub (ha'.mul (hasDerivAt_cos w))
  rw [(hd.congr_of_eventuallyEq he).deriv]
  ring

private def F (t c : ℝ) := t * (1 + c + c ^ 2) - (1 + 2 * c)

private def P (t c : ℝ) :=
  1 + 2 * c + 2 * t * (1 + c + c ^ 2) - t ^ 2 * (1 + 5 * c + 2 * c ^ 2 + c ^ 3)

private theorem F_nonneg {t c : ℝ} (hc : 0 < c) (hl : 3 ≤ t * (2 + c)) : 0 ≤ F t c := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2 + c by positivity)
  unfold F
  linarith only [sq_nonneg (1 - c),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 + c + c ^ 2 by positivity)]

private theorem P_nonneg {t c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (ht : 1 ≤ t)
    (hu : 3 * (1 + c) * t ≤ 5 + c) : 0 ≤ P t c := by
  have hz := sub_nonneg.mpr hc'
  have ht' := sub_nonneg.mpr ht
  have hu' := sub_nonneg.mpr hu
  apply nonneg_of_mul_nonneg_left _ (show 0 < (3 * (1 + c)) ^ 2 by positivity)
  calc
    _ = (1 - c) ^ 3 * (c + 2) * (c + 7) +
        (5 + c - 3 * (1 + c) * t) *
          ((1 + 5 * c + 2 * c ^ 2 + c ^ 3) * (2 * (1 - c) + 3 * (1 + c) * (t - 1)) +
            6 * (1 + c) * (4 * c + c ^ 2 + c ^ 3)) := by unfold P; ring
    _ ≥ 0 := by positivity

private theorem scaled_difference (hs : sin w ≠ 0) :
    sin w ^ 2 * (D₁ w - D₀ w) =
      P (w / sin w) (cos w) + (2 - 5 / 4 * w) * F (w / sin w) (cos w) := by
  rw [D₁, D₀, deriv2_B_eq hs, deriv_B_eq hs, (hasDerivAt_deriv_A hs).deriv, deriv_A_eq hs]
  unfold K A P F
  field_simp
  linear_combination -w * (12 * cos w * w + 5 * sin w * w - 16 * sin w) *
    (sin_sq_add_cos_sq w)

theorem D₀_le_D₁ (hw : w ∈ Ioo (0 : ℝ) (π / 2)) : D₀ w ≤ D₁ w := by
  have hs := sin_pos hw
  have hc := cos_pos hw
  have ht := (one_lt_div hs).mpr (sin_lt hw.1)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hs)
  rw [scaled_difference hs.ne']
  exact add_nonneg (P_nonneg hc (cos_le_one w) ht.le (ratio_upper hw))
    (mul_nonneg (sub_nonneg.mpr (angle_bound hw).le) (F_nonneg hc (ratio_lower hw)))

private theorem product_factor_pos (hw : w ∈ Ioo (0 : ℝ) (π / 2)) :
    0 < (5 * A w - 3) / 3 - 5 / 4 * w := by
  have h : 0 < (w ^ 2 - 1) ^ 2 / 27 + 17 / 27 * (w - 1) ^ 2 + w / 108 :=
    add_pos_of_nonneg_of_pos (by positivity) (div_pos hw.1 (by norm_num))
  linarith only [h, (quartic_le_K hw).trans (K_le_A_sub_one hw)]

private theorem scaled_product (hs : sin w ≠ 0) :
    sin w ^ 2 * ((A w - 1) * D₀ w - (deriv A w / 2) ^ 2 / 3) =
      (A w - 1 - K w) * (A w - 1 - K w + (2 - 5 / 4 * w) * K w) +
        K w ^ 2 * ((5 * A w - 3) / 3 - 5 / 4 * w) := by
  rw [D₀, (hasDerivAt_deriv_A hs).deriv, deriv_A_eq hs]
  unfold A
  field_simp
  ring

theorem strict_product_bound (hw : w ∈ Ioo (0 : ℝ) (π / 2)) :
    (deriv A w / 2) ^ 2 / 3 < (A w - 1) * D₀ w := by
  have hs := sin_pos hw
  have hw' := hw.1
  have hk : 0 < K w := lt_of_lt_of_le (by positivity) (quartic_le_K hw)
  have hgap := sub_nonneg.mpr (K_le_A_sub_one hw)
  have hangle := sub_pos.mpr (angle_bound hw)
  apply sub_pos.mp
  apply (mul_pos_iff_of_pos_left (sq_pos_of_pos hs)).mp
  rw [scaled_product hs.ne']
  exact add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos (sq_pos_of_pos hk) (product_factor_pos hw))

end DelaunayStretch.WedgeCurvature
