module

public import DelaunayDirect.WeakPrice.IntegratedErrors.TransverseBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

variable {a b : ℝ}

section Line

variable {lo hi : ℝ} {ψ f : ℝ → ℝ}

theorem integral_mul_lineDeriv_eq_lineDeriv_mul
    (hψ : AbsolutelyContinuousOnInterval ψ a b) (hf : AbsolutelyContinuousOnInterval f a b)
    (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    (∫ x in a..b, ψ x * lineDeriv f lo hi x) =
      ψ b * f b - ψ a * f a - ∫ x in a..b, lineDeriv ψ lo hi x * f x := by
  have h : (∫ x in a..b, lineDeriv ψ lo hi x * f x) = ∫ x in a..b, deriv ψ x * f x :=
    intervalIntegral.integral_congr_uIoo fun x hx =>
      congrArg (· * f x) (lineDeriv_eqOn_deriv ψ ha hb hx)
  rw [h, ← hψ.integral_mul_deriv_eq_deriv_mul hf]
  exact intervalIntegral.integral_congr_uIoo fun x hx =>
    congrArg (ψ x * ·) (lineDeriv_eqOn_deriv f ha hb hx)

theorem setIntegral_mul_lineDeriv_eq_neg (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi)
    (hψ : AbsolutelyContinuousOnInterval ψ a b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hzero : ψ a = 0 ∧ ψ b = 0) :
    (∫ x in Icc a b, ψ x * lineDeriv f lo hi x) =
      -(∫ x in Icc a b, lineDeriv ψ lo hi x * f x) := by
  have h := integral_mul_lineDeriv_eq_lineDeriv_mul hψ hf
    (mem_Icc.mpr ⟨ha, hab.trans hb⟩) (mem_Icc.mpr ⟨ha.trans hab, hb⟩)
  simpa only [hzero.1, hzero.2, zero_mul, sub_zero, zero_sub,
    intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc] using h

end Line

section Fubini

variable {F : Params → ℝ} (hF : IntegrableOn F (Icc a b ×ˢ transverseBox))

include hF

theorem integral_strip_t_inner :
    (∫ P in Icc a b ×ˢ transverseBox, F P) =
      ∫ q in transverseBox, ∫ t in Icc a b, F (t, q) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hF]

theorem ae_integrableOn_transverse :
    ∀ᵐ t ∂volume.restrict (Icc a b), IntegrableOn (fun q => F (t, q)) transverseBox := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  exact hF.prod_right_ae

theorem integral_strip_k_inner :
    (∫ P in Icc a b ×ˢ transverseBox, F P) =
      ∫ t in Icc a b, ∫ z in Icc (0 : ℝ) 1, ∫ k in Icc (-1 : ℝ) 1, F (t, k, z) := by
  rw [Measure.volume_eq_prod, setIntegral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [ae_integrableOn_transverse hF] with t ht
  rw [IntegrableOn, transverseBox, Measure.volume_eq_prod, ← Measure.prod_restrict] at ht
  rw [transverseBox, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ ht]

theorem integral_strip_z_inner :
    (∫ P in Icc a b ×ˢ transverseBox, F P) =
      ∫ t in Icc a b, ∫ k in Icc (-1 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, F (t, k, z) := by
  rw [Measure.volume_eq_prod, setIntegral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [ae_integrableOn_transverse hF] with t ht
  rw [transverseBox, Measure.volume_eq_prod, setIntegral_prod _ ht]

end Fubini

variable {ψ f : Params → ℝ}

theorem integral_mul_dt_eq_neg (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hψ : ∀ q ∈ transverseBox, AbsolutelyContinuousOnInterval (fun t => ψ (t, q)) a b)
    (hf : ∀ q ∈ transverseBox, AbsolutelyContinuousOnInterval (fun t => f (t, q)) a b)
    (hzero : ∀ q ∈ transverseBox, ψ (a, q) = 0 ∧ ψ (b, q) = 0)
    (h₁ : IntegrableOn (fun P => ψ P * dt f P) (Icc a b ×ˢ transverseBox))
    (h₂ : IntegrableOn (fun P => dt ψ P * f P) (Icc a b ×ˢ transverseBox)) :
    (∫ P in Icc a b ×ˢ transverseBox, ψ P * dt f P) =
      -(∫ P in Icc a b ×ˢ transverseBox, dt ψ P * f P) := by
  rw [integral_strip_t_inner h₁, integral_strip_t_inner h₂, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_transverseBox fun q hq =>
    setIntegral_mul_lineDeriv_eq_neg ha hab hb (hψ q hq) (hf q hq) (hzero q hq)

theorem integral_mul_dk_eq_neg
    (hψ : ∀ t ∈ Icc a b, ∀ z ∈ Icc (0 : ℝ) 1,
      AbsolutelyContinuousOnInterval (fun k => ψ (t, k, z)) (-1) 1)
    (hf : ∀ t ∈ Icc a b, ∀ z ∈ Icc (0 : ℝ) 1,
      AbsolutelyContinuousOnInterval (fun k => f (t, k, z)) (-1) 1)
    (hzero : ∀ t ∈ Icc a b, ∀ z ∈ Icc (0 : ℝ) 1, ψ (t, -1, z) = 0 ∧ ψ (t, 1, z) = 0)
    (h₁ : IntegrableOn (fun P => ψ P * dk f P) (Icc a b ×ˢ transverseBox))
    (h₂ : IntegrableOn (fun P => dk ψ P * f P) (Icc a b ×ˢ transverseBox)) :
    (∫ P in Icc a b ×ˢ transverseBox, ψ P * dk f P) =
      -(∫ P in Icc a b ×ˢ transverseBox, dk ψ P * f P) := by
  rw [integral_strip_k_inner h₁, integral_strip_k_inner h₂, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Icc fun z hz =>
    setIntegral_mul_lineDeriv_eq_neg le_rfl (by norm_num) le_rfl
      (hψ t ht z hz) (hf t ht z hz) (hzero t ht z hz)

theorem integral_mul_dz_eq_neg
    (hψ : ∀ t ∈ Icc a b, ∀ k ∈ Icc (-1 : ℝ) 1,
      AbsolutelyContinuousOnInterval (fun z => ψ (t, k, z)) 0 1)
    (hf : ∀ t ∈ Icc a b, ∀ k ∈ Icc (-1 : ℝ) 1,
      AbsolutelyContinuousOnInterval (fun z => f (t, k, z)) 0 1)
    (hzero : ∀ t ∈ Icc a b, ∀ k ∈ Icc (-1 : ℝ) 1, ψ (t, k, 0) = 0 ∧ ψ (t, k, 1) = 0)
    (h₁ : IntegrableOn (fun P => ψ P * dz f P) (Icc a b ×ˢ transverseBox))
    (h₂ : IntegrableOn (fun P => dz ψ P * f P) (Icc a b ×ˢ transverseBox)) :
    (∫ P in Icc a b ×ˢ transverseBox, ψ P * dz f P) =
      -(∫ P in Icc a b ×ˢ transverseBox, dz ψ P * f P) := by
  rw [integral_strip_z_inner h₁, integral_strip_z_inner h₂, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Icc fun k hk =>
    setIntegral_mul_lineDeriv_eq_neg le_rfl zero_le_one le_rfl
      (hψ t ht k hk) (hf t ht k hk) (hzero t ht k hk)

end DelaunayDirect.WeakPrice.IntegratedErrors
