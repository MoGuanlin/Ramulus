module

public import DelaunayStretch.UpperBound.SignedCircleCosts.SecondVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Filter Real
open scoped Topology

variable {H : ℝ → ℝ} {Z : ℝ → Pt} {k C : ℝ}

theorem mark_curvature {h ℓ : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hH : ∀ᶠ t in 𝓝 ℓ, H t = H ℓ + (parallelRail h t - parallelRail h ℓ))
    (hD : ∀ᶠ t in 𝓝 ℓ, x (Z t) = x (Z ℓ) + (t - ℓ) * C) :
    deriv (deriv (sideExcess k H Z)) ℓ = k * deriv (deriv (parallelRail h)) ℓ ∧
      0 < deriv (deriv (sideExcess k H Z)) ℓ := by
  let F := fun t => k * (H ℓ + (parallelRail h t - parallelRail h ℓ)) -
    (x (Z ℓ) + (t - ℓ) * C)
  have he : sideExcess k H Z =ᶠ[𝓝 ℓ] F := by
    filter_upwards [hH, hD] with t ht hd
    rw [sideExcess, ht, hd]
  have hd (t : ℝ) : HasDerivAt F (k * deriv (parallelRail h) t - C) t := by
    have hf := (hasDerivAt_parallelRail hh t).differentiableAt.hasDerivAt
    have hm := ((hf.sub_const (parallelRail h ℓ)).const_add (H ℓ)).const_mul k
    have hz := (((hasDerivAt_id' t).sub_const ℓ).mul_const C).const_add (x (Z ℓ))
    simpa only [one_mul] using hm.fun_sub hz
  rw [he.deriv.deriv_eq, funext fun t => (hd t).deriv, deriv_sub_const, deriv_const_mul_field]
  exact ⟨rfl, mul_pos hk (deriv2_parallelRail_pos hh hℓ)⟩

def projectedRotation (X W θ : ℝ) : ℝ := X * cos θ + W * sin θ

@[simp] theorem projectedRotation_zero (X W : ℝ) : projectedRotation X W 0 = X := by
  simp [projectedRotation]

theorem hasDerivAt_projectedRotation {θ : ℝ → ℝ} {t v : ℝ}
    (hθ : HasDerivAt θ v t) (X W : ℝ) :
    HasDerivAt (fun u => projectedRotation X W (θ u))
      (projectedRotation W (-X) (θ t) * v) t := by
  refine ((hθ.cos.const_mul X).fun_add (hθ.sin.const_mul W)).congr_deriv ?_
  unfold projectedRotation
  ring

def twoRailTurn (μ a₀ a : ℝ) : ℝ := μ * (sin a - sin a₀)

@[simp] theorem twoRailTurn_base (μ a₀ : ℝ) : twoRailTurn μ a₀ a₀ = 0 := by
  simp [twoRailTurn]

theorem twoRailTurn_iff {μ ν a₀ b φ ψ : ℝ}
    (h : ψ - φ = μ * sin a₀ - ν * sin b) (a τ : ℝ) :
    ψ + τ - φ = μ * sin a - ν * sin b ↔ τ = twoRailTurn μ a₀ a := by
  unfold twoRailTurn
  constructor
  · intro ht
    linear_combination ht - h
  · intro ht
    linear_combination h + ht

theorem hasDerivAt_twoRailTurn (μ a₀ a : ℝ) :
    HasDerivAt (twoRailTurn μ a₀) (μ * cos a) a :=
  ((hasDerivAt_sin a).sub_const (sin a₀)).const_mul μ

variable {a₀ μ K X W : ℝ} {J : ℝ → ℝ}

private theorem hasDerivAt_twoRailNumerator (k K C X W μ a₀ a : ℝ) :
    HasDerivAt (fun t => k * (K - t) - cos t * C - projectedRotation X W (twoRailTurn μ a₀ t))
      (sin a * C - k - projectedRotation W (-X) (twoRailTurn μ a₀ a) * (μ * cos a)) a := by
  have hm := ((hasDerivAt_id' a).const_sub K).const_mul k
  have hr := hasDerivAt_projectedRotation (hasDerivAt_twoRailTurn μ a₀ a) X W
  refine ((hm.fun_sub ((hasDerivAt_cos a).mul_const C)).fun_sub hr).congr_deriv ?_
  ring

variable (he : ∀ᶠ a in 𝓝 a₀, sin a * J a =
    k * (K - a) - cos a * C - projectedRotation X W (twoRailTurn μ a₀ a))

include he in
theorem contDiffAt_of_twoRail (hs : sin a₀ ≠ 0) : ContDiffAt ℝ 2 J a₀ := by
  have hd : ContDiffAt ℝ 2 (fun a => (k * (K - a) - cos a * C -
      projectedRotation X W (twoRailTurn μ a₀ a)) / sin a) a₀ := by
    unfold projectedRotation twoRailTurn
    fun_prop (disch := exact hs)
  apply hd.congr_of_eventuallyEq
  filter_upwards [he, continuous_sin.continuousAt.eventually_ne hs] with a ha hsa
  exact (eq_div_iff hsa).mpr ((mul_comm _ _).trans ha)

variable (hstat : deriv J a₀ = 0)

include he hstat in
theorem twoRail_variations (hs : sin a₀ ≠ 0) :
    cos a₀ * J a₀ = sin a₀ * C - k - μ * cos a₀ * W ∧
    sin a₀ * deriv (deriv J) a₀ - sin a₀ * J a₀ =
      cos a₀ * C + μ * sin a₀ * W + μ ^ 2 * cos a₀ ^ 2 * X := by
  have hj := contDiffAt_of_twoRail he hs
  have hprod : (fun a => sin a * J a) =ᶠ[𝓝 a₀] fun a =>
      k * (K - a) - cos a * C - projectedRotation X W (twoRailTurn μ a₀ a) := he
  have hfirst : (fun a => cos a * J a + sin a * deriv J a) =ᶠ[𝓝 a₀] fun a =>
      sin a * C - k - projectedRotation W (-X) (twoRailTurn μ a₀ a) * (μ * cos a) := by
    filter_upwards [hprod.deriv, hj.eventually (by norm_num)] with a ha hja
    have hd := (hja.differentiableAt (by norm_num)).hasDerivAt
    rwa [((hasDerivAt_sin a).fun_mul hd).deriv,
      (hasDerivAt_twoRailNumerator k K C X W μ a₀ a).deriv] at ha
  constructor
  · simpa [hstat, mul_comm W] using hfirst.eq_of_nhds
  · have hd := (hj.differentiableAt (by norm_num)).hasDerivAt
    have hdd := (hj.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    have hl := ((hasDerivAt_cos a₀).fun_mul hd).fun_add ((hasDerivAt_sin a₀).fun_mul hdd)
    have hr := hasDerivAt_projectedRotation (hasDerivAt_twoRailTurn μ a₀ a₀) W (-X)
    have hd' := (((hasDerivAt_sin a₀).mul_const C).sub_const k).fun_sub
      (hr.fun_mul ((hasDerivAt_cos a₀).const_mul μ))
    have hsecond := hl.unique (hd'.congr_of_eventuallyEq hfirst)
    simp only [hstat, twoRailTurn_base, projectedRotation_zero] at hsecond
    linear_combination hsecond

include he hstat in
theorem deriv2_twoRail (hs : sin a₀ ≠ 0) (hc : cos a₀ ≠ 0) :
    deriv (deriv J) a₀ =
      ((C - k * sin a₀) / cos a₀ + μ ^ 2 * cos a₀ ^ 2 * X) / sin a₀ := by
  obtain ⟨h₁, h₂⟩ := twoRail_variations he hstat hs
  field_simp
  linear_combination sin a₀ * h₁ + cos a₀ * h₂ + C * sin_sq_add_cos_sq a₀

include he hstat in
theorem twoRail_curvature (ha : 0 < a₀) (hac : a₀ < π / 2)
    (hk : 0 < k) (hC : k ≤ C) (hX : 0 < X) :
    deriv (deriv J) a₀ =
      ((C - k * sin a₀) / cos a₀ + μ ^ 2 * cos a₀ ^ 2 * X) / sin a₀ ∧
      0 < deriv (deriv J) a₀ := by
  have hs := sin_pos_of_pos_of_lt_pi ha (hac.trans (half_lt_self pi_pos))
  have hlo := (neg_lt_zero.mpr pi_div_two_pos).trans ha
  have hc := cos_pos_of_mem_Ioo ⟨hlo, hac⟩
  have hs₁ : sin a₀ < 1 := by
    simpa using sin_lt_sin_of_lt_of_le_pi_div_two hlo.le le_rfl hac
  have hp := sub_pos.mpr ((mul_lt_of_lt_one_right hk hs₁).trans_le hC)
  rw [deriv2_twoRail he hstat hs.ne' hc.ne']
  exact ⟨rfl, div_pos (add_pos_of_pos_of_nonneg (div_pos hp hc) (by positivity)) hs⟩

end DelaunayStretch.SignedCircleCosts
