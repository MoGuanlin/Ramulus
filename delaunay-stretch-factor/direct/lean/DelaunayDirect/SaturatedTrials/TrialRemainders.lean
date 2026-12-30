import DelaunayDirect.SaturatedTrials.TrialHorizontal

namespace DelaunayDirect.SaturatedTrials

open Real Filter Topology
open scoped ContDiff

noncomputable section

structure StationaryAtZero (f : ℝ → ℝ) (a : ℝ) : Prop where
  nearby : ∀ᶠ ξ in 𝓝 0, DifferentiableAt ℝ f ξ
  first : HasDerivAt f 0 0
  second : HasDerivAt (deriv f) a 0

namespace StationaryAtZero

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const_add (hf : StationaryAtZero f a) (c : ℝ) :
    StationaryAtZero (fun ξ => c + f ξ) a where
  nearby := hf.nearby.mono fun _ h => h.const_add c
  first := hf.first.const_add c
  second := by
    rw [deriv_const_add']
    exact hf.second

theorem add (hf : StationaryAtZero f a) (hg : StationaryAtZero g b) :
    StationaryAtZero (fun ξ => f ξ + g ξ) (a + b) where
  nearby := (hf.nearby.and hg.nearby).mono fun _ h => h.1.fun_add h.2
  first := (hf.first.fun_add hg.first).congr_deriv (add_zero _)
  second := (hf.second.fun_add hg.second).congr_of_eventuallyEq
    ((hf.nearby.and hg.nearby).mono fun _ h => deriv_fun_add h.1 h.2)

theorem sub (hf : StationaryAtZero f a) (hg : StationaryAtZero g b) :
    StationaryAtZero (fun ξ => f ξ - g ξ) (a - b) where
  nearby := (hf.nearby.and hg.nearby).mono fun _ h => h.1.fun_sub h.2
  first := (hf.first.fun_sub hg.first).congr_deriv (sub_zero _)
  second := (hf.second.fun_sub hg.second).congr_of_eventuallyEq
    ((hf.nearby.and hg.nearby).mono fun _ h => deriv_fun_sub h.1 h.2)

variable {w x : ℝ → ℝ}

theorem weighted_remainder (hw : ContDiffAt ℝ ∞ w 0) (hx : ContDiffAt ℝ ∞ x 0)
    (hx₀ : x 0 = 0) (hb : HasDerivAt x b 0)
    (hf : ∀ y, HasDerivAt f (g y) y) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hg : HasDerivAt g a 0) :
    StationaryAtZero (fun ξ => w ξ * f (x ξ)) (w 0 * a * b ^ 2) := by
  have hd : ∀ᶠ ξ in 𝓝 0, HasDerivAt (fun s => w s * f (x s))
      (deriv w ξ * f (x ξ) + w ξ * (g (x ξ) * deriv x ξ)) ξ := by
    filter_upwards [(hw.of_le (m := 1) (by simp)).eventually (by simp),
      (hx.of_le (m := 1) (by simp)).eventually (by simp)] with ξ hwξ hxξ
    exact hwξ.differentiableAt_one.hasDerivAt.fun_mul
      ((hf (x ξ)).comp ξ hxξ.differentiableAt_one.hasDerivAt)
  refine ⟨hd.mono fun _ h => h.differentiableAt, hd.self_of_nhds.congr_deriv ?_, ?_⟩
  · simp only [hx₀, hf₀, hg₀, mul_zero, zero_mul, add_zero]
  · have hw₁ := (hw.differentiableAt (by simp)).hasDerivAt
    have hw₂ := ((hw.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
    have hx₂ := ((hx.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt
    have hleft := hw₂.fun_mul ((hf (x 0)).comp 0 hb)
    have hright := hw₁.fun_mul ((hg.comp_of_eq 0 hb hx₀.symm).fun_mul hx₂)
    refine ((hleft.fun_add hright).congr_of_eventuallyEq
      (hd.mono fun _ h => h.deriv)).congr_deriv ?_
    simp only [Function.comp_apply, hx₀, hf₀, hg₀, hb.deriv]
    ring

theorem weighted_cosine (hw : ContDiffAt ℝ ∞ w 0) (hx : ContDiffAt ℝ ∞ x 0)
    (hx₀ : x 0 = 0) (hb : HasDerivAt x b 0) :
    StationaryAtZero (fun ξ => w ξ * (1 - cos (x ξ))) (w 0 * b ^ 2) := by
  have hd (y : ℝ) : HasDerivAt (fun u => 1 - cos u) (sin y) y :=
    ((hasDerivAt_cos y).const_sub 1).congr_deriv (neg_neg _)
  simpa only [cos_zero, mul_one] using
    weighted_remainder hw hx hx₀ hb hd (by simp) sin_zero (hasDerivAt_sin 0)

theorem weighted_sine (hw : ContDiffAt ℝ ∞ w 0) (hx : ContDiffAt ℝ ∞ x 0)
    (hx₀ : x 0 = 0) (hb : HasDerivAt x b 0) :
    StationaryAtZero (fun ξ => w ξ * (sin (x ξ) - x ξ)) 0 := by
  have hd (y : ℝ) : HasDerivAt (fun u => sin u - u) (cos y - 1) y :=
    (hasDerivAt_sin y).fun_sub (hasDerivAt_id' y)
  simpa only [sin_zero, neg_zero, mul_zero, zero_mul] using
    weighted_remainder hw hx hx₀ hb hd (by simp) (by simp) ((hasDerivAt_cos 0).sub_const 1)

end StationaryAtZero

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial)

theorem remainders_zero (hp : P.Strict) (v : ℝ) :
    t.cosineTerms v 0 = 0 ∧ t.sineRemainder v 0 = 0 := by
  simp [cosineTerms, sineRemainder, t.Δq_zero hp]

theorem cosineTerms_derivatives (hp : P.Strict) (v : ℝ) :
    StationaryAtZero (t.cosineTerms v) (t.𝒜 v * t.bi ^ 2 + t.ℬ v * t.bq ^ 2) := by
  have hs := (t.eventually_variation hp).self_of_nhds
  have hl := StationaryAtZero.weighted_cosine (w := fun _ => t.𝒜 v)
    contDiffAt_const t.smooth_Δi.contDiffAt t.Δi_zero t.hasDerivAt_Δi
  have hr := StationaryAtZero.weighted_cosine (w := fun ξ => t.rHat ξ / t.r * t.ℬ v)
    ((hs.smooth_rHat.div_const t.r).mul contDiffAt_const) hs.smooth_Δq
    (t.Δq_zero hp) (t.hasDerivAt_Δq hp)
  rw [t.rHat_zero hp, div_self (t.r_pos hp).ne', one_mul] at hr
  exact hl.add hr

theorem sineRemainder_derivatives (hp : P.Strict) (v : ℝ) :
    StationaryAtZero (t.sineRemainder v) 0 := by
  have hs := (t.eventually_variation hp).self_of_nhds
  have hl := StationaryAtZero.weighted_sine (w := fun _ => t.H v t.i)
    contDiffAt_const t.smooth_Δi.contDiffAt t.Δi_zero t.hasDerivAt_Δi
  have hr := StationaryAtZero.weighted_sine (w := fun ξ => t.rHat ξ * t.H v t.j)
    (hs.smooth_rHat.mul contDiffAt_const) hs.smooth_Δq (t.Δq_zero hp) (t.hasDerivAt_Δq hp)
  exact sub_zero (0 : ℝ) ▸ hl.sub hr

end Pattern.FreeTrial

end

end DelaunayDirect.SaturatedTrials
