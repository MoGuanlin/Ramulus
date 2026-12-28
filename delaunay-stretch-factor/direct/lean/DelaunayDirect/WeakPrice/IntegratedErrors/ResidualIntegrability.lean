module

public import DelaunayDirect.WeakPrice.IntegratedErrors.ReadingLipschitz
public import DelaunayDirect.WeakPrice.IntegratedErrors.AngularComparison
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory
open scoped ENNReal

variable {f : Params → ℝ} {V ρ : ℝ} {P : Params}

private theorem measurable_lineDeriv {g : Params → ℝ → ℝ} {x : Params → ℝ}
    (hg : Continuous g.uncurry) (hx : Measurable x) (a b : ℝ) :
    Measurable (fun P => lineDeriv (g P) a b (x P)) := by
  unfold lineDeriv
  exact Measurable.ite (measurableSet_Ioo.preimage hx)
    ((measurable_deriv_with_param hg).comp (measurable_id.prodMk hx)) measurable_const

theorem measurable_dt (hf : Continuous f) : Measurable (dt f) := by
  refine measurable_lineDeriv (g := fun P t => f (t, P.2)) ?_ measurable_fst 0 1
  unfold Function.uncurry
  fun_prop

theorem measurable_dk (hf : Continuous f) : Measurable (dk f) := by
  refine measurable_lineDeriv (g := fun P k => f (P.1, k, P.2.2)) ?_ measurable_snd.fst (-1) 1
  unfold Function.uncurry
  fun_prop

theorem measurable_dz (hf : Continuous f) : Measurable (dz f) := by
  refine measurable_lineDeriv (g := fun P z => f (P.1, P.2.1, z)) ?_ measurable_snd.snd 0 1
  unfold Function.uncurry
  fun_prop

theorem measurable_B (hf : Continuous f) : Measurable (B f) := by
  have ht := measurable_dt hf
  have hk := measurable_dk hf
  have hz := measurable_dz hf
  have hc : Measurable c := (show Differentiable ℝ c from
    fun t => (hasDerivAt_c t).differentiableAt).continuous.measurable
  unfold B angular w
  fun_prop

theorem measurable_E (hf : Continuous f) (V : ℝ) : Measurable (E f V) := by
  have hb := measurable_B hf
  have hz := measurable_dz hf
  have hl : Measurable l := (show Differentiable ℝ l from
    fun t => (hasDerivAt_l t).differentiableAt).continuous.measurable
  unfold E
  fun_prop

theorem measurable_M (hf : Continuous f) : Measurable (M f) :=
  (measurable_dt hf).neg.max measurable_const

theorem M_le_abs_dt (f : Params → ℝ) (P : Params) : M f P ≤ |dt f P| :=
  max_le (neg_le_abs _) (abs_nonneg _)

theorem ReadingLaws.E_le_abs_dt_add (hf : ReadingLaws f V) (hP : P ∈ Q) :
    E f V P ≤ |dt f P| + 6 := by
  have ht : w P.1 * dt f P ≤ |dt f P| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (w_nonneg hP.1)).trans
      (mul_le_of_le_one_left (abs_nonneg _) ((w_le_quarter _).trans (by norm_num)))
  have hc : |c P.1 * (f P - P.2.1 * dk f P - P.2.2 * dz f P)| ≤ 5 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_c_le _)).trans (hf.abs_remainder_le hP)
  have hb : B f P ≤ |dt f P| + 6 := by
    unfold B angular
    linarith only [ht, le_of_abs_le hc, (hf.dk_mem hP).2]
  have h0 : 0 ≤ |dt f P| + 6 := by positivity
  refine (E_le_iff h0).mpr fun v hv => ?_
  obtain ⟨hv₁, hv₂⟩ := upperSemicircle_bounds hv
  have hz : dz f P * v.1 ≤ V := by
    apply le_of_abs_le
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv₁).trans (hf.abs_dz_le hP)
  have hlz := mul_nonneg (l_nonneg hP.1) hP.2.2.1
  rw [H, mul_assoc (l P.1 * P.2.2), add_sub_right_comm]
  exact (add_le_of_nonpos_left (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hz hlz))).trans
    ((mul_le_mul_of_nonneg_right hb hv₂.1).trans (mul_le_of_le_one_right h0 hv₂.2))

theorem ReadingLaws.integrableOn_residuals_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {R : α → Params} {C : ℝ} (hf : ReadingLaws f V)
    (hc : Continuous f) (ht : ∀ P ∈ Q, |dt f P| ≤ C) (hs : MeasurableSet s)
    (hμ : μ s < ∞) (hR : Measurable R) (hQ : MapsTo R s Q) :
    IntegrableOn (fun x => E f V (R x)) s μ ∧ IntegrableOn (fun x => M f (R x)) s μ := by
  constructor
  · refine IntegrableOn.of_bound hμ ((measurable_E hc V).comp hR).aestronglyMeasurable (C + 6) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (E_nonneg _ _ _)]
    exact (hf.E_le_abs_dt_add (hQ hx)).trans (add_le_add_left (ht _ (hQ hx)) _)
  · refine IntegrableOn.of_bound hμ ((measurable_M hc).comp hR).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (M_nonneg _ _)]
    exact (M_le_abs_dt _ _).trans (ht _ (hQ hx))

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m}

theorem integrableOn_E_add_M (hp : p.Feasible) :
    IntegrableOn (fun P => E p.interpolant p.V P + M p.interpolant P) Q := by
  have hQ : volume Q < ∞ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top
  obtain ⟨hE, hM⟩ := hp.readingLaws.integrableOn_residuals_comp p.continuous_interpolant
    (fun _ h => hp.abs_dt_interpolant_le h) measurableSet_Q hQ measurable_id (mapsTo_id _)
  exact hE.add hM

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
