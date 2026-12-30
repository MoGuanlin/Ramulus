import DelaunayDirect.EndRegions.RawReward
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
namespace DelaunayDirect.EndRegions
open Filter Real Set Topology

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z s x a : ℝ}

lemma j_hasDerivAt_trial (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    HasDerivAt (j z) ((1 + z * cos s) / (1 + cos (j z s))) s := by
  have hd := (hasDerivAt_id' s).fun_add ((hasDerivAt_sin s).const_mul z)
  rw [div_eq_inv_mul, ← one_div]
  exact (e_hasDerivAt (j_input_mem hz hs)).comp_of_eq s hd rfl

lemma r_hasDerivAt_trial (φ : ℝ) (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    HasDerivAt (r φ z) ((1 + z * cos s) / (1 + cos (j z s)) - 1) s := by
  rw [sub_eq_neg_add]
  exact ((hasDerivAt_id' s).const_sub φ).fun_add (j_hasDerivAt_trial hz hs)

lemma mul_sinc_eq_sin (x : ℝ) : x * sinc x = sin x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

lemma mass_balance (x : ℝ) (ha : a ∈ Ioc 0 bCap) :
    m P x a - sin a * Gslope P x = cos a * (G P x - m P x a) := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  unfold m massWith
  field_simp
  ring

def trialE (φ z s : ℝ) :=
  let μ := m P (r φ z s) (j z s)
  (G P (r φ z s) - μ) * sinc (s - j z s) - μ * cos s

private lemma trialE_factor (φ : ℝ) (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap) :
    let μ := m P (r φ z s) (j z s)
    (μ * (1 + z * cos s) - sin (j z s) * Gslope P (r φ z s)) * sin s -
      sin (j z s) * cos s * G P (r φ z s) = (s - j z s) * trialE P φ z s := by
  intro μ
  rw [trialE, mul_sub (s - j z s), mul_left_comm (s - j z s) _ (sinc _),
    mul_sinc_eq_sin, sin_sub]
  linear_combination sin s * mass_balance P (r φ z s) (j_mem hz hs) -
    μ * cos s * j_add_sin z s

theorem w_hasDerivAt_trial (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap)
    (ht : r φ z s ≠ T M) (hf : r φ z s ≠ F M) :
    HasDerivAt (w P φ z) ((s - j z s) * trialE P φ z s / sin s ^ 2) s := by
  have hsin := sin_pos_on_cap hs
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (j_mem hz hs))
  have hp := (j_hasDerivAt_trial hz hs).sin.fun_div (hasDerivAt_sin s) hsin.ne'
  have hg := (G_hasDerivAt_of_ne P ht hf).comp s (r_hasDerivAt_trial φ hz hs)
  refine (hp.fun_mul hg).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [eq_div_iff (pow_ne_zero 2 hsin.ne')]
  apply Eq.trans _ (trialE_factor P φ hz hs)
  unfold m massWith
  field_simp
  ring

theorem w_trial_deriv (hz : z ∈ Icc (-1) 1) (hs : s ∈ Ioc 0 bCap)
    (ht : r φ z s ≠ T M) (hf : r φ z s ≠ F M) :
    sin s ^ 2 * deriv (w P φ z) s = (s - j z s) * trialE P φ z s := by
  rw [(w_hasDerivAt_trial P hz hs ht hf).deriv,
    mul_div_cancel₀ _ (pow_ne_zero 2 (sin_pos_on_cap hs).ne')]

lemma nonneg_of_left_max {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivWithinAt f d (Iio s) s)
    (hmax : ∀ᶠ y in 𝓝[<] s, f y ≤ f s) : 0 ≤ d := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp hd)
  filter_upwards [self_mem_nhdsWithin, hmax] with y hy h
  rw [slope_comm, slope_nonneg_iff_of_le (le_of_lt hy)]
  exact h

end DelaunayDirect.EndRegions
