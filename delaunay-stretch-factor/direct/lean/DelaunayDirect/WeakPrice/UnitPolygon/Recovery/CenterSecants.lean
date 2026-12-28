module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SmoothedValue
import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.IntegratedBound
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Function MeasureTheory Metric Filter
open scoped Topology

variable {b : ℕ} {V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p q : Center}

theorem Ψ_add_center (b : ℕ) (p : Center) (x : State) :
    Ψ b p (x + (0, p)) = Ψ b 0 x := by
  rw [← Ψ_shift_center b 0 p, show ((0, (0 : Center)) : State) = 0 from rfl,
    sub_zero, add_sub_cancel_right]

theorem add_center_mem_valueBox (hb : 32 ≤ b) (hp : p ∈ thickening (η b) (centerBox b))
    {x : State} (hx : x ∈ support (Ψ b 0)) : x + (0, p) ∈ valueBox b := by
  apply Ψ_support_subset_valueBox_of_mem_thickening hb hp
  rwa [mem_support, Ψ_add_center]

section

local instance : Measure.IsAddHaarMeasure (volume : Measure State) := by
  simp only [State, Measure.volume_eq_prod]
  apply Measure.prod.instIsAddHaarMeasure

theorem integrable_shifted_valueAt_mul_Ψ (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ thickening (η b) (centerBox b)) :
    Integrable (fun x : State => valueAt Q (x + (0, p)) * Ψ b 0 x) := by
  simpa only [Ψ_add_center] using
    (integrable_valueAt_mul_Ψ_of_mem_thickening hq hb hp).comp_add_right (0, p)

theorem smoothedValue_eq_integral_shift (hb : 32 ≤ b)
    (hp : p ∈ thickening (η b) (centerBox b)) :
    smoothedValue b Q p = ∫ x : State, valueAt Q (x + (0, p)) * Ψ b 0 x := by
  rw [smoothedValue_eq_integral_of_mem_thickening hb hp,
    ← integral_add_right_eq_self (fun x => valueAt Q x * Ψ b p x) (0, p)]
  simp only [Ψ_add_center]

end

theorem smoothedValue_sub_le_of_forall (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ thickening (η b) (centerBox b)) (hr : q ∈ thickening (η b) (centerBox b))
    {C : ℝ} (h : ∀ x : State, x + (0, p) ∈ valueBox b → x + (0, q) ∈ valueBox b →
      valueAt Q (x + (0, p)) - valueAt Q (x + (0, q)) ≤ C) :
    smoothedValue b Q p - smoothedValue b Q q ≤ C := by
  rw [smoothedValue_eq_integral_shift hb hp, smoothedValue_eq_integral_shift hb hr,
    sub_le_iff_le_add']
  simpa only [one_mul] using integral_mul_Ψ_le_of_support (a := 1) (C := C)
    (integrable_shifted_valueAt_mul_Ψ hq hb hp) (integrable_shifted_valueAt_mul_Ψ hq hb hr)
    (fun x hx => by
      rw [one_mul, ← sub_le_iff_le_add']
      exact h x (add_center_mem_valueBox hb hp hx) (add_center_mem_valueBox hb hr hx))

theorem smoothedValue_sub_mem_Icc_of_forall (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ thickening (η b) (centerBox b)) (hr : q ∈ thickening (η b) (centerBox b))
    {a c : ℝ} (h : ∀ x : State, x + (0, p) ∈ valueBox b → x + (0, q) ∈ valueBox b →
      valueAt Q (x + (0, p)) - valueAt Q (x + (0, q)) ∈ Icc a c) :
    smoothedValue b Q p - smoothedValue b Q q ∈ Icc a c := by
  refine ⟨?_, smoothedValue_sub_le_of_forall hq hb hp hr fun x hx hy => (h x hx hy).2⟩
  rw [← neg_le_neg_iff, neg_sub]
  exact smoothedValue_sub_le_of_forall hq hb hr hp fun x hy hx => by
    simpa only [neg_sub] using neg_le_neg (h x hx hy).1

variable {t t₁ t₂ k k₁ k₂ z z₁ z₂ : ℝ}

theorem smoothedValue_mono_t (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp₁ : (t₁, k, z) ∈ thickening (η b) (centerBox b))
    (hp₂ : (t₂, k, z) ∈ thickening (η b) (centerBox b)) (ht : t₁ ≤ t₂) :
    smoothedValue b Q (t₁, k, z) ≤ smoothedValue b Q (t₂, k, z) := by
  apply sub_nonpos.mp
  apply smoothedValue_sub_le_of_forall hq hb hp₁ hp₂
  intro x h₁ h₂
  exact sub_nonpos.mpr (hq.mono_t h₁.1 h₁.2.2.1 h₁.2.2.2 h₁.2.1 h₂.2.1
    (add_le_add le_rfl ht))

theorem smoothedValue_k_secant (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp₁ : (t, k₁, z) ∈ thickening (η b) (centerBox b))
    (hp₂ : (t, k₂, z) ∈ thickening (η b) (centerBox b)) (hk : k₁ ≤ k₂) :
    smoothedValue b Q (t, k₂, z) - smoothedValue b Q (t, k₁, z) ∈ Icc 0 (k₂ - k₁) := by
  apply smoothedValue_sub_mem_Icc_of_forall hq hb hp₂ hp₁
  intro x h₂ h₁
  simpa only [valueAt, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub] using
    hq.k_secant h₁.1 h₁.2.1 h₁.2.2.1 h₂.2.2.1 h₁.2.2.2 (add_le_add le_rfl hk)

theorem smoothedValue_z_lipschitz (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp₁ : (t, k, z₁) ∈ thickening (η b) (centerBox b))
    (hp₂ : (t, k, z₂) ∈ thickening (η b) (centerBox b)) :
    |smoothedValue b Q (t, k, z₂) - smoothedValue b Q (t, k, z₁)| ≤ V * |z₂ - z₁| := by
  rw [abs_le, ← mem_Icc]
  apply smoothedValue_sub_mem_Icc_of_forall hq hb hp₂ hp₁
  intro x h₂ h₁
  rw [mem_Icc, ← abs_le]
  simpa only [valueAt, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub] using
    hq.z_lipschitz h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2 h₂.2.2.2

theorem fderiv_mem_of_forward_secants {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x v : E} {U : Set E} {S : Set ℝ} (hd : DifferentiableAt ℝ F x)
    (hU : U ∈ 𝓝 x) (hS : IsClosed S)
    (h : ∀ r : ℝ, 0 < r → x + r • v ∈ U → (F (x + r • v) - F x) / r ∈ S) :
    fderiv ℝ F x v ∈ S := by
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  apply hS.mem_of_tendsto (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, ht hU] with r hr hu
  rw [smul_eq_mul, ← div_eq_inv_mul]
  exact h r hr hu

theorem fderiv_smoothedValue_t_nonneg (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) : 0 ≤ fderiv ℝ (smoothedValue b Q) p (1, 0, 0) := by
  obtain ⟨t, k, z⟩ := p
  have hp' := self_subset_thickening (η_pos b) _ hp
  refine fderiv_mem_of_forward_secants (S := Ici 0)
    ((contDiff_smoothedValue hq).differentiable (by norm_num) _)
    (isOpen_thickening.mem_nhds hp') isClosed_Ici ?_
  intro r hr hu
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at hu ⊢
  exact div_nonneg (sub_nonneg.mpr (smoothedValue_mono_t hq hb hp' hu
    (le_add_of_nonneg_right hr.le))) hr.le

theorem fderiv_smoothedValue_k_mem_Icc (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) : fderiv ℝ (smoothedValue b Q) p (0, 1, 0) ∈ Icc 0 1 := by
  obtain ⟨t, k, z⟩ := p
  have hp' := self_subset_thickening (η_pos b) _ hp
  refine fderiv_mem_of_forward_secants ((contDiff_smoothedValue hq).differentiable (by norm_num) _)
    (isOpen_thickening.mem_nhds hp') isClosed_Icc ?_
  intro r hr hu
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at hu ⊢
  have h := smoothedValue_k_secant hq hb hp' hu (le_add_of_nonneg_right hr.le)
  rw [add_sub_cancel_left] at h
  exact ⟨div_nonneg h.1 hr.le, (div_le_one hr).mpr h.2⟩

theorem abs_fderiv_smoothedValue_z_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) : |fderiv ℝ (smoothedValue b Q) p (0, 0, 1)| ≤ V := by
  obtain ⟨t, k, z⟩ := p
  have hp' := self_subset_thickening (η_pos b) _ hp
  rw [abs_le, ← mem_Icc]
  refine fderiv_mem_of_forward_secants ((contDiff_smoothedValue hq).differentiable (by norm_num) _)
    (isOpen_thickening.mem_nhds hp') isClosed_Icc ?_
  intro r hr hu
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at hu ⊢
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  simpa only [add_sub_cancel_left, abs_of_pos hr] using smoothedValue_z_lipschitz hq hb hp' hu

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
