module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.ChangeOfVariables
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Function MeasureTheory Metric
open scoped Convolution

variable {b : ℕ} {V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {Θ : State → ℝ} {p : Center}

def translatedTestIntegral (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (Θ : State → ℝ)
    (u : State) : ℝ :=
  ∫ x in valueBox b, valueAt Q x * Θ (x - u)

private theorem translatedTestIntegral_eq_convolution :
    translatedTestIntegral b Q Θ =
      (valueBox b).indicator (valueAt Q) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun x => Θ (-x)) := by
  funext u
  rw [translatedTestIntegral, ← integral_indicator (isCompact_valueBox b).measurableSet,
    convolution_mul]
  simp only [indicator_mul_left, neg_sub]

theorem integrable_indicator_valueAt (hq : CoreValueSpec b V Q) :
    Integrable ((valueBox b).indicator (valueAt Q)) :=
  (integrable_indicator_iff (isCompact_valueBox b).measurableSet).mpr (integrableOn_valueAt hq)

theorem contDiff_translatedTestIntegral (hq : CoreValueSpec b V Q) {n : ℕ∞}
    (hc : HasCompactSupport Θ) (hd : ContDiff ℝ n Θ) :
    ContDiff ℝ n (translatedTestIntegral b Q Θ) := by
  rw [translatedTestIntegral_eq_convolution]
  have hr : HasCompactSupport (fun x => Θ (-x)) := hc.comp_homeomorph (Homeomorph.neg State)
  exact hr.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_indicator_valueAt hq).locallyIntegrable (hd.comp contDiff_id.neg)

theorem fderiv_translatedTestIntegral_apply (hq : CoreValueSpec b V Q)
    (hc : HasCompactSupport Θ) (hd : ContDiff ℝ 1 Θ) (u v : State) :
    fderiv ℝ (translatedTestIntegral b Q Θ) u v =
      -(∫ x in valueBox b, valueAt Q x * fderiv ℝ Θ (x - u) v) := by
  have : Measure.IsAddHaarMeasure (volume : Measure State) := by
    simp only [State, Measure.volume_eq_prod]
    apply Measure.prod.instIsAddHaarMeasure
  have hi := (integrable_indicator_valueAt hq).locallyIntegrable
  have hr : HasCompactSupport (fun x => Θ (-x)) := hc.comp_homeomorph (Homeomorph.neg State)
  have hs : ContDiff ℝ 1 (fun x => Θ (-x)) := hd.comp contDiff_id.neg
  have hneg (a : State) : fderiv ℝ (fun x => Θ (-x)) a v = -fderiv ℝ Θ (-a) v := by
    have h := ((hd.differentiable one_ne_zero (-a)).hasFDerivAt.comp a
      (hasFDerivAt_id (𝕜 := ℝ) a).neg)
    change fderiv ℝ (Θ ∘ Neg.neg) a v = _
    rw [h.fderiv, ContinuousLinearMap.comp_apply]
    exact map_neg (fderiv ℝ Θ (-a)) v
  rw [translatedTestIntegral_eq_convolution,
    (hr.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hi hs u).fderiv,
    convolution_precompR_apply _ hi (hr.fderiv ℝ) (hs.continuous_fderiv one_ne_zero),
    convolution_mul, ← integral_indicator (isCompact_valueBox b).measurableSet]
  simp only [hneg, neg_sub, mul_neg, integral_neg, indicator_mul_left]

def smoothedValue (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : Center) : ℝ :=
  ∫ x in valueBox b, valueAt Q x * Ψ b p x

theorem Ψ_shift_center (b : ℕ) (p q : Center) (x : State) :
    Ψ b p (x - ((0, q) - (0, p))) = Ψ b q x := by
  simp only [Ψ, Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero, sub_sub, sub_add_cancel]

theorem smoothedValue_eq_translatedTestIntegral (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ)
    (p : Center) :
    smoothedValue b Q = translatedTestIntegral b Q (Ψ b p) ∘
      (fun q => (0, q) - (0, p)) := by
  funext q
  simp only [comp_apply, smoothedValue, translatedTestIntegral, Ψ_shift_center]

theorem contDiff_smoothedValue (hq : CoreValueSpec b V Q) :
    ContDiff ℝ 2 (smoothedValue b Q) := by
  rw [smoothedValue_eq_translatedTestIntegral b Q 0]
  exact (contDiff_translatedTestIntegral hq (n := 2) (Ψ_compact b 0)
    (Ψ_contDiff b 0)).comp (by fun_prop)

theorem fderiv_smoothedValue_eq_setIntegral (hq : CoreValueSpec b V Q) (p v : Center) :
    fderiv ℝ (smoothedValue b Q) p v =
      -(∫ x in valueBox b, valueAt Q x * fderiv ℝ (Ψ b p) x (0, v)) := by
  have hd : HasFDerivAt (fun q : Center => ((0, q) : State) - (0, p))
      (ContinuousLinearMap.inr ℝ ℝ Center) p :=
    (ContinuousLinearMap.inr ℝ ℝ Center).hasFDerivAt.sub_const _
  have hc := contDiff_translatedTestIntegral hq (n := 2) (Ψ_compact b p) (Ψ_contDiff b p)
  rw [smoothedValue_eq_translatedTestIntegral b Q p,
    ((hc.differentiable (by norm_num) _).hasFDerivAt.comp p hd).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    fderiv_translatedTestIntegral_apply hq (Ψ_compact b p) ((Ψ_contDiff b p).of_le (by norm_num))]
  simp only [sub_self, sub_zero]

theorem Ψ_support_subset_valueBox_of_mem_thickening (hb : 32 ≤ b)
    (hp : p ∈ thickening (η b) (centerBox b)) : support (Ψ b p) ⊆ valueBox b := by
  obtain ⟨q, hq, hd⟩ := mem_thickening_iff.mp hp
  intro x hx
  rw [mem_support, ← Ψ_shift_center b q p] at hx
  apply enlargedBox_subset_valueBox hb hq
  apply mem_enlargedBox_of_norm_sub_lt hb (Ψ_support hx)
  rw [sub_sub_cancel, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_right (norm_nonneg _), ← dist_eq_norm]
  exact hd

theorem Ψ_support_subset_valueBox (hb : 32 ≤ b) (hp : p ∈ centerBox b) :
    support (Ψ b p) ⊆ valueBox b :=
  Ψ_support_subset_valueBox_of_mem_thickening hb (self_subset_thickening (η_pos b) _ hp)

theorem setIntegral_valueAt_mul_eq_integral (hs : support Θ ⊆ valueBox b) :
    (∫ x in valueBox b, valueAt Q x * Θ x) = ∫ x, valueAt Q x * Θ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
    mul_eq_zero_of_right _ (notMem_support.mp fun h => hx (hs h))

theorem integrable_valueAt_mul_of_support (hq : CoreValueSpec b V Q)
    (hc : Continuous Θ) (hs : support Θ ⊆ valueBox b) :
    Integrable (fun x => valueAt Q x * Θ x) :=
  (integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_right (valueAt Q) Θ).trans hs)).mp
    ((integrableOn_valueAt hq).mul_continuousOn hc.continuousOn (isCompact_valueBox b))

theorem smoothedValue_eq_integral_of_mem_thickening (hb : 32 ≤ b)
    (hp : p ∈ thickening (η b) (centerBox b)) :
    smoothedValue b Q p = ∫ x, valueAt Q x * Ψ b p x :=
  setIntegral_valueAt_mul_eq_integral (Ψ_support_subset_valueBox_of_mem_thickening hb hp)

theorem smoothedValue_eq_integral (hb : 32 ≤ b) (hp : p ∈ centerBox b) :
    smoothedValue b Q p = ∫ x, valueAt Q x * Ψ b p x :=
  setIntegral_valueAt_mul_eq_integral (Ψ_support_subset_valueBox hb hp)

theorem integrable_valueAt_mul_Ψ_of_mem_thickening (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ thickening (η b) (centerBox b)) :
    Integrable (fun x => valueAt Q x * Ψ b p x) :=
  integrable_valueAt_mul_of_support hq (Ψ_contDiff b p).continuous
    (Ψ_support_subset_valueBox_of_mem_thickening hb hp)

theorem integrable_valueAt_mul_Ψ (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) : Integrable (fun x => valueAt Q x * Ψ b p x) :=
  integrable_valueAt_mul_Ψ_of_mem_thickening hq hb (self_subset_thickening (η_pos b) _ hp)

theorem fderiv_Ψ_support (v : State) :
    support (fun x => fderiv ℝ (Ψ b p) x v) ⊆ support (Ψ b p) := by
  intro x hx he
  have hmin : IsLocalMin (Ψ b p) x :=
    Filter.Eventually.of_forall fun u => he.le.trans (Ψ_nonneg b p u)
  exact hx (by simp [hmin.fderiv_eq_zero])

theorem fderiv_smoothedValue_apply (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (v : Center) :
    fderiv ℝ (smoothedValue b Q) p v = -(∫ x, valueAt Q x * fderiv ℝ (Ψ b p) x (0, v)) := by
  rw [fderiv_smoothedValue_eq_setIntegral hq]
  exact congrArg Neg.neg (setIntegral_valueAt_mul_eq_integral
    ((fderiv_Ψ_support (0, v)).trans (Ψ_support_subset_valueBox hb hp)))

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
