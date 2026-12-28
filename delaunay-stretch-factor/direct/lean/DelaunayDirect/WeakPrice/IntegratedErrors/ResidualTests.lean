module

public import DelaunayDirect.WeakPrice.IntegratedErrors.VanishingErrors
import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set Filter MeasureTheory
open scoped Topology

theorem isCompact_Q : IsCompact Q :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem integrableOn_readingH_of_partials {K : Set Params} {f : Params → ℝ}
    (hK : IsCompact K) (hf : IntegrableOn f K) (ht : IntegrableOn (dt f) K)
    (hk : IntegrableOn (dk f) K) (hz : IntegrableOn (dz f) K) (v : ℝ × ℝ) (V : ℝ) :
    IntegrableOn (readingH v f V) K := by
  have hl : Continuous l := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_l t).continuousAt
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_c t).continuousAt
  have hlz : ContinuousOn (fun P : Params => l P.1 * P.2.2) K := by fun_prop
  have hkk := IntegrableOn.continuousOn_mul (g := fun P => P.2.1) (by fun_prop) hk hK
  have hzz := IntegrableOn.continuousOn_mul (g := fun P => P.2.2) (by fun_prop) hz hK
  have hr := IntegrableOn.continuousOn_mul (g := fun P => c P.1) (by fun_prop)
    ((hf.sub hkk).sub hzz) hK
  have hw := IntegrableOn.continuousOn_mul (g := fun P => w P.1) (by unfold w; fun_prop) ht hK
  have hb := (hw.add hr).add hk
  have hrad := IntegrableOn.continuousOn_mul hlz hz hK
  exact ((hrad.integrable.mul_const v.1).add (hb.integrable.mul_const v.2)).sub
    ((hlz.integrableOn_compact hK).integrable.mul_const V)

variable {ψ : Params → ℝ} {v : ℝ × ℝ}

namespace Trial.Feasible

section Trial

variable {m : ℕ} {p : Trial m}

theorem integrableOn_dt (hp : p.Feasible) : IntegrableOn (dt p.interpolant) Q := by
  refine IntegrableOn.of_bound isCompact_Q.measure_lt_top
    (measurable_dt p.continuous_interpolant).aestronglyMeasurable (4 * (m : ℝ) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Q] with P hP
  exact hp.abs_dt_interpolant_le hP

theorem integrableOn_dk (hp : p.Feasible) : IntegrableOn (dk p.interpolant) Q := by
  refine IntegrableOn.of_bound isCompact_Q.measure_lt_top
    (measurable_dk p.continuous_interpolant).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Q] with P hP
  obtain ⟨h₀, h₁⟩ := hp.readingLaws.dk_mem hP
  exact (Real.norm_of_nonneg h₀).le.trans h₁

theorem integrableOn_dz (hp : p.Feasible) : IntegrableOn (dz p.interpolant) Q := by
  refine IntegrableOn.of_bound isCompact_Q.measure_lt_top
    (measurable_dz p.continuous_interpolant).aestronglyMeasurable p.V ?_
  filter_upwards [ae_restrict_mem measurableSet_Q] with P hP
  exact hp.readingLaws.abs_dz_le hP

theorem integrableOn_readingH (hp : p.Feasible) (v : ℝ × ℝ) :
    IntegrableOn (readingH v p.interpolant p.V) Q :=
  integrableOn_readingH_of_partials isCompact_Q
    (p.continuous_interpolant.continuousOn.integrableOn_compact isCompact_Q)
    hp.integrableOn_dt hp.integrableOn_dk hp.integrableOn_dz v p.V

theorem integrableOn_mul_readingH (hp : p.Feasible) (hψ : ContinuousOn ψ Q) (v : ℝ × ℝ) :
    IntegrableOn (fun P => ψ P * readingH v p.interpolant p.V P) Q :=
  IntegrableOn.continuousOn_mul hψ (hp.integrableOn_readingH v) isCompact_Q

theorem integrableOn_mul_neg_dt (hp : p.Feasible) (hψ : ContinuousOn ψ Q) :
    IntegrableOn (fun P => ψ P * -dt p.interpolant P) Q :=
  IntegrableOn.continuousOn_mul hψ hp.integrableOn_dt.neg isCompact_Q

theorem integrableOn_mul_E (hp : p.Feasible) (hψ : ContinuousOn ψ Q) :
    IntegrableOn (fun P => ψ P * E p.interpolant p.V P) Q :=
  IntegrableOn.continuousOn_mul hψ hp.integrableOn_E isCompact_Q

theorem integrableOn_mul_M (hp : p.Feasible) (hψ : ContinuousOn ψ Q) :
    IntegrableOn (fun P => ψ P * M p.interpolant P) Q :=
  IntegrableOn.continuousOn_mul hψ hp.integrableOn_M isCompact_Q

theorem integral_mul_readingH_le (hp : p.Feasible) (hψ : ContinuousOn ψ Q)
    (h₀ : ∀ P ∈ Q, 0 ≤ ψ P) (hv : v ∈ upperSemicircle) :
    (∫ P in Q, ψ P * readingH v p.interpolant p.V P) ≤
      ∫ P in Q, ψ P * E p.interpolant p.V P :=
  setIntegral_mono_on (hp.integrableOn_mul_readingH hψ v) (hp.integrableOn_mul_E hψ)
    measurableSet_Q fun P hP => mul_le_mul_of_nonneg_left (H_le_E _ _ P hv) (h₀ P hP)

theorem integral_mul_neg_dt_le (hp : p.Feasible) (hψ : ContinuousOn ψ Q)
    (h₀ : ∀ P ∈ Q, 0 ≤ ψ P) :
    (∫ P in Q, ψ P * -dt p.interpolant P) ≤ ∫ P in Q, ψ P * M p.interpolant P :=
  setIntegral_mono_on (hp.integrableOn_mul_neg_dt hψ) (hp.integrableOn_mul_M hψ)
    measurableSet_Q fun P hP => mul_le_mul_of_nonneg_left (le_max_left _ _) (h₀ P hP)

variable {C : ℝ}

private theorem norm_integral_mul_residual_le (hp : p.Feasible) {R : Params → ℝ}
    (hC : ∀ P ∈ Q, ‖ψ P‖ ≤ C)
    (hR : ∀ P, R P ∈ Icc 0 (E p.interpolant p.V P + M p.interpolant P)) :
    ‖∫ P in Q, ψ P * R P‖ ≤ C * A p.interpolant p.V := by
  rw [A, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hp.integrableOn_E_add_M.integrable.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Q] with P hP
  rw [norm_mul, Real.norm_of_nonneg (hR P).1]
  exact mul_le_mul (hC P hP) (hR P).2 (hR P).1 ((norm_nonneg _).trans (hC P hP))

theorem norm_integral_mul_E_le (hp : p.Feasible) (hC : ∀ P ∈ Q, ‖ψ P‖ ≤ C) :
    ‖∫ P in Q, ψ P * E p.interpolant p.V P‖ ≤ C * A p.interpolant p.V :=
  hp.norm_integral_mul_residual_le hC fun P =>
    ⟨E_nonneg _ _ P, le_add_of_nonneg_right (M_nonneg _ P)⟩

theorem norm_integral_mul_M_le (hp : p.Feasible) (hC : ∀ P ∈ Q, ‖ψ P‖ ≤ C) :
    ‖∫ P in Q, ψ P * M p.interpolant P‖ ≤ C * A p.interpolant p.V :=
  hp.norm_integral_mul_residual_le hC fun P =>
    ⟨M_nonneg _ P, le_add_of_nonneg_left (E_nonneg _ _ P)⟩

end Trial

variable {ι : Type*} {L : Filter ι} {m : ι → ℕ} {p : ∀ i, Trial (m i)}
  (hp : ∀ᶠ i in L, (p i).Feasible)
  (hA : Tendsto (fun i => A (p i).interpolant (p i).V) L (𝓝 0))
  (hψ : ContinuousOn ψ Q)

include hp hA hψ

theorem tendsto_integral_mul_E_zero :
    Tendsto (fun i => ∫ P in Q, ψ P * E (p i).interpolant (p i).V P) L (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_Q.exists_bound_of_continuousOn hψ
  refine squeeze_zero_norm' (hp.mono fun _ hi => hi.norm_integral_mul_E_le hC) ?_
  simpa only [mul_zero] using hA.const_mul C

theorem tendsto_integral_mul_M_zero :
    Tendsto (fun i => ∫ P in Q, ψ P * M (p i).interpolant P) L (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_Q.exists_bound_of_continuousOn hψ
  refine squeeze_zero_norm' (hp.mono fun _ hi => hi.norm_integral_mul_M_le hC) ?_
  simpa only [mul_zero] using hA.const_mul C

variable [L.NeBot] {a : ℝ}

theorem limit_integral_mul_readingH_nonpos (h₀ : ∀ P ∈ Q, 0 ≤ ψ P)
    (hv : v ∈ upperSemicircle)
    (ha : Tendsto (fun i => ∫ P in Q, ψ P * readingH v (p i).interpolant (p i).V P) L (𝓝 a)) :
    a ≤ 0 :=
  le_of_tendsto_of_tendsto ha (tendsto_integral_mul_E_zero hp hA hψ)
    (hp.mono fun _ hi => hi.integral_mul_readingH_le hψ h₀ hv)

theorem limit_integral_mul_neg_dt_nonpos (h₀ : ∀ P ∈ Q, 0 ≤ ψ P)
    (ha : Tendsto (fun i => ∫ P in Q, ψ P * -dt (p i).interpolant P) L (𝓝 a)) :
    a ≤ 0 :=
  le_of_tendsto_of_tendsto ha (tendsto_integral_mul_M_zero hp hA hψ)
    (hp.mono fun _ hi => hi.integral_mul_neg_dt_le hψ h₀)

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
