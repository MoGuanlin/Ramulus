module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.CenterSecants
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Function MeasureTheory Metric

variable {b : ℕ} {V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {Θ : State → ℝ} {v : State}

def testDerivative (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (v : State) (Θ : State → ℝ) : ℝ :=
  -(∫ x, valueAt Q x * fderiv ℝ Θ x v)

theorem hasCompactSupport_of_tsupport_subset_valueBox (hs : tsupport Θ ⊆ valueBox b) :
    HasCompactSupport Θ :=
  (isCompact_valueBox b).of_isClosed_subset (isClosed_tsupport Θ) hs

theorem integrable_valueAt_mul_fderiv_of_tsupport (hq : CoreValueSpec b V Q)
    (hd : ContDiff ℝ 1 Θ) (hs : tsupport Θ ⊆ valueBox b) (v : State) :
    Integrable (fun x => valueAt Q x * fderiv ℝ Θ x v) :=
  integrable_valueAt_mul_of_support hq
    ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ v).trans hs))

theorem testDerivative_eq_fderiv (hq : CoreValueSpec b V Q)
    (hd : ContDiff ℝ 1 Θ) (hs : tsupport Θ ⊆ valueBox b) (v : State) :
    testDerivative Q v Θ = fderiv ℝ (translatedTestIntegral b Q Θ) 0 v := by
  rw [fderiv_translatedTestIntegral_apply hq (hasCompactSupport_of_tsupport_subset_valueBox hs) hd]
  simp only [sub_zero, testDerivative]
  exact congrArg Neg.neg (setIntegral_valueAt_mul_eq_integral
    ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ v).trans hs))).symm

theorem tsupport_Ψ_subset_interior_valueBox (hb : 32 ≤ b) {p : Center}
    (hp : p ∈ centerBox b) : tsupport (Ψ b p) ⊆ interior (valueBox b) := by
  have hc : IsClosed (testBox b p) :=
    isClosed_Icc.prod (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))
  intro x hx
  have hx' := closure_minimal Ψ_support hc hx
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨η b, η_pos b, ?_⟩)
  intro y hy
  exact enlargedBox_subset_valueBox hb hp (mem_enlargedBox_of_norm_sub_lt hb hx'
    (by rwa [← dist_eq_norm, ← mem_ball]))

theorem testDerivative_Ψ (hq : CoreValueSpec b V Q) (hb : 32 ≤ b) {p : Center}
    (hp : p ∈ centerBox b) (w : Center) :
    testDerivative Q (0, w) (Ψ b p) = fderiv ℝ (smoothedValue b Q) p w :=
  (fderiv_smoothedValue_apply hq hb hp w).symm

theorem translatedTestIntegral_sub_zero (hq : CoreValueSpec b V Q) (hc : Continuous Θ)
    (hs : support Θ ⊆ valueBox b) {u : State} (hu : MapsTo (· + u) (support Θ) (valueBox b)) :
    translatedTestIntegral b Q Θ u - translatedTestIntegral b Q Θ 0 =
      ∫ x, (valueAt Q (x + u) - valueAt Q x) * Θ x := by
  have : Measure.IsAddHaarMeasure (volume : Measure State) := by
    simp only [State, Measure.volume_eq_prod]
    apply Measure.prod.instIsAddHaarMeasure
  have ht : support (fun x => Θ (x - u)) ⊆ valueBox b := by
    intro x hx
    simpa only [sub_add_cancel] using hu (show x - u ∈ support Θ from hx)
  have hc' : Continuous (fun x => Θ (x - u)) := hc.comp (continuous_id.sub continuous_const)
  have hi : Integrable (fun x => valueAt Q (x + u) * Θ x) := by
    simpa only [add_sub_cancel_right] using
      (integrable_valueAt_mul_of_support hq hc' ht).comp_add_right u
  simp only [translatedTestIntegral, sub_zero, sub_mul]
  rw [integral_sub hi (integrable_valueAt_mul_of_support hq hc hs),
    setIntegral_valueAt_mul_eq_integral ht, setIntegral_valueAt_mul_eq_integral hs,
    ← integral_add_right_eq_self (fun x => valueAt Q x * Θ (x - u)) u]
  simp only [add_sub_cancel_right]

theorem testDerivative_mem_of_forward_secants (hq : CoreValueSpec b V Q)
    (hd : ContDiff ℝ 1 Θ) (hs : tsupport Θ ⊆ interior (valueBox b)) {S : Set ℝ}
    (hS : IsClosed S) (h : ∀ r : ℝ, 0 < r → MapsTo (· + r • v) (support Θ) (valueBox b) →
      (∫ x, (valueAt Q (x + r • v) - valueAt Q x) / r * Θ x) ∈ S) :
    testDerivative Q v Θ ∈ S := by
  have hs' := hs.trans interior_subset
  have hc := hasCompactSupport_of_tsupport_subset_valueBox hs'
  obtain ⟨δ, hδ, ht⟩ := hc.exists_thickening_subset_open isOpen_interior hs
  rw [testDerivative_eq_fderiv hq hd hs' v]
  refine fderiv_mem_of_forward_secants
    ((contDiff_translatedTestIntegral hq (n := 1) hc hd).differentiable one_ne_zero 0)
    (ball_mem_nhds 0 hδ) hS ?_
  intro r hr hu
  rw [zero_add] at hu ⊢
  have hm : MapsTo (· + r • v) (support Θ) (valueBox b) := by
    intro x hx
    refine interior_subset (ht (mem_thickening_iff.mpr ⟨x, subset_tsupport Θ hx, ?_⟩))
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using mem_ball.mp hu
  rw [translatedTestIntegral_sub_zero hq hd.continuous ((subset_tsupport Θ).trans hs') hm,
    ← integral_div]
  simpa only [div_mul_eq_mul_div] using h r hr hm

theorem testDerivative_nonneg_of_mono (hq : CoreValueSpec b V Q)
    (hd : ContDiff ℝ 1 Θ) (hs : tsupport Θ ⊆ interior (valueBox b)) (hn : ∀ x, 0 ≤ Θ x)
    (h : ∀ x ∈ valueBox b, ∀ r : ℝ, 0 < r → x + r • v ∈ valueBox b →
      valueAt Q x ≤ valueAt Q (x + r • v)) :
    0 ≤ testDerivative Q v Θ := by
  refine testDerivative_mem_of_forward_secants hq hd hs (S := Ici 0) isClosed_Ici ?_
  intro r hr hm
  apply integral_nonneg
  intro x
  by_cases hx : Θ x = 0
  · simp only [Pi.zero_apply, hx, mul_zero, le_refl]
  have hx' := interior_subset (hs (subset_tsupport Θ hx))
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (h x hx' r hr (hm hx))) hr.le) (hn x)

theorem abs_testDerivative_le_of_secants (hq : CoreValueSpec b V Q)
    (hd : ContDiff ℝ 1 Θ) (hs : tsupport Θ ⊆ interior (valueBox b)) {C : ℝ}
    (h : ∀ x ∈ valueBox b, ∀ r : ℝ, 0 < r → x + r • v ∈ valueBox b →
      |valueAt Q (x + r • v) - valueAt Q x| ≤ C * r) :
    |testDerivative Q v Θ| ≤ C * ∫ x, |Θ x| := by
  have hi : Integrable Θ := hd.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_of_tsupport_subset_valueBox (hs.trans interior_subset))
  rw [abs_le, ← mem_Icc]
  refine testDerivative_mem_of_forward_secants hq hd hs isClosed_Icc ?_
  intro r hr hm
  rw [mem_Icc, ← abs_le, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul C) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hx : Θ x = 0
  · simp only [hx, abs_zero, mul_zero, le_refl]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  exact h x (interior_subset (hs (subset_tsupport Θ hx))) r hr (hm hx)

theorem testDerivative_t_nonneg (hq : CoreValueSpec b V Q)
    (hd : ContDiff ℝ 1 Θ) (hs : tsupport Θ ⊆ interior (valueBox b)) (hn : ∀ x, 0 ≤ Θ x) :
    0 ≤ testDerivative Q (0, 1, 0, 0) Θ := by
  apply testDerivative_nonneg_of_mono hq hd hs hn
  rintro ⟨σ, t, k, z⟩ hx r hr hu
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at hu ⊢
  exact hq.mono_t hx.1 hx.2.2.1 hx.2.2.2 hx.2.1 hu.2.1 (le_add_of_nonneg_right hr.le)

private theorem valueAt_k_forward (hq : CoreValueSpec b V Q) {x : State} (hx : x ∈ valueBox b)
    {r : ℝ} (hr : 0 < r) (hu : x + r • ((0, 0, 1, 0) : State) ∈ valueBox b) :
    valueAt Q (x + r • ((0, 0, 1, 0) : State)) - valueAt Q x ∈ Icc 0 r := by
  obtain ⟨σ, t, k, z⟩ := x
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at hu ⊢
  simpa only [valueAt, add_sub_cancel_left] using
    hq.k_secant hx.1 hx.2.1 hx.2.2.1 hu.2.2.1 hx.2.2.2 (le_add_of_nonneg_right hr.le)

theorem abs_testDerivative_k_le (hq : CoreValueSpec b V Q)
    (hd : ContDiff ℝ 1 Θ) (hs : tsupport Θ ⊆ interior (valueBox b)) :
    |testDerivative Q (0, 0, 1, 0) Θ| ≤ ∫ x, |Θ x| := by
  refine (abs_testDerivative_le_of_secants hq hd hs (C := 1) ?_).trans_eq (one_mul _)
  intro x hx r hr hu
  have hk := valueAt_k_forward hq hx hr hu
  rw [abs_of_nonneg hk.1, one_mul]
  exact hk.2

theorem abs_testDerivative_z_le (hq : CoreValueSpec b V Q)
    (hd : ContDiff ℝ 1 Θ) (hs : tsupport Θ ⊆ interior (valueBox b)) :
    |testDerivative Q (0, 0, 0, 1) Θ| ≤ V * ∫ x, |Θ x| := by
  apply abs_testDerivative_le_of_secants hq hd hs
  rintro ⟨σ, t, k, z⟩ hx r hr hu
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at hu ⊢
  simpa only [valueAt, add_sub_cancel_left, abs_of_pos hr] using
    hq.z_lipschitz hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hu.2.2.2

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
