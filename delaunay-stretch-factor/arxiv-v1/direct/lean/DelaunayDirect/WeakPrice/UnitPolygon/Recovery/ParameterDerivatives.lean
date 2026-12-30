module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.ChangeOfVariables
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function MeasureTheory

def drift (y : ℝ) (x : State) : State :=
  (c₀ x.2.1, w₀ x.2.1, 1 - c₀ x.2.1 * x.2.2.1, y - c₀ x.2.1 * x.2.2.2)

def coordDiv (F : State → State) (x : State) : ℝ :=
  deriv (fun σ => (F (σ, x.2)).1) x.1 +
  deriv (fun t => (F (x.1, t, x.2.2)).2.1) x.2.1 +
  deriv (fun k => (F (x.1, x.2.1, k, x.2.2.2)).2.2.1) x.2.2.1 +
  deriv (fun z => (F (x.1, x.2.1, x.2.2.1, z)).2.2.2) x.2.2.2

theorem hasDerivAt_w₀ (t : ℝ) : HasDerivAt w₀ (1 - 2 * t) t := by
  apply ((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)).congr_deriv
  ring

theorem hasDerivAt_lam (t : ℝ) : HasDerivAt lam (4 * t - 2) t := by
  apply ((((hasDerivAt_id' t).const_sub 1).fun_pow 2).fun_add
    (hasDerivAt_pow 2 t)).congr_deriv
  norm_num
  ring

theorem coordDiv_drift (y : ℝ) (x : State) :
    coordDiv (drift y) x = deriv w₀ x.2.1 - 2 * c₀ x.2.1 := by
  have hd (a u : ℝ) : deriv (fun v => a - c₀ x.2.1 * v) u = -c₀ x.2.1 :=
    ((hasDerivAt_const_mul _).const_sub a).deriv
  simp only [coordDiv, drift, deriv_const, hd]
  ring

@[simp] theorem Dₕ_zero (t : ℝ) : Dₕ 0 t = 1 := by simp [Dₕ]
@[simp] theorem Aminus_zero (t : ℝ) : Aminus 0 t = 1 := by simp [Aminus]
@[simp] theorem uₕ_zero (t : ℝ) : uₕ 0 t = 0 := by simp [uₕ]
@[simp] theorem tMinus_zero (t : ℝ) : tMinus 0 t = t := by simp [tMinus]

theorem hasDerivAt_Dₕ_zero (t : ℝ) : HasDerivAt (fun h => Dₕ h t) 0 0 := by
  have hd := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (ℓ t ^ 2)).const_sub 1
  simpa [Dₕ] using hd.sqrt (by simp)

theorem hasDerivAt_Aminus_zero (t : ℝ) :
    HasDerivAt (fun h => Aminus h t) (-c₀ t) 0 := by
  simpa only [Aminus, zero_sub] using
    (hasDerivAt_Dₕ_zero t).fun_sub (hasDerivAt_const_mul (c₀ t))

theorem hasDerivAt_uₕ_zero (t : ℝ) : HasDerivAt (fun h => uₕ h t) (ℓ t / 2) 0 := by
  apply (((hasDerivAt_id' (0 : ℝ)).mul_const (ℓ t)).fun_div
    ((hasDerivAt_Dₕ_zero t).const_add 1) (by simp)).congr_deriv
  rw [Dₕ_zero]
  ring

theorem hasDerivAt_tMinus_zero (t : ℝ) :
    HasDerivAt (fun h => tMinus h t) (-w₀ t) 0 := by
  have du := hasDerivAt_uₕ_zero t
  have dn := (du.const_mul (1 - t)).const_sub t
  have dd := (du.const_mul (2 * t - 1)).const_add 1
  apply (dn.fun_div dd (by simp)).congr_deriv
  calc
    _ = -lam t * (ℓ t / 2) := by rw [uₕ_zero, lam]; ring
    _ = -w₀ t := by rw [ℓ]; field_simp [(lam_pos t).ne']

private theorem hasDerivAt_affine_zero (t a v : ℝ) :
    HasDerivAt (fun h => (a - v * h) / Aminus h t) (-(v - c₀ t * a)) 0 := by
  apply (((hasDerivAt_const_mul v).const_sub a).fun_div
    (hasDerivAt_Aminus_zero t) (by simp)).congr_deriv
  rw [Aminus_zero]
  ring

theorem hasDerivAt_ℐ_zero (y : ℝ) (x : State) :
    HasDerivAt (fun h => ℐ y h x) (-drift y x) 0 := by
  obtain ⟨σ, t, k, z⟩ := x
  have dσ : HasDerivAt (fun h => σ + log (Aminus h t)) (-c₀ t) 0 := by
    simpa using ((hasDerivAt_Aminus_zero t).log (by simp)).const_add σ
  have dk := hasDerivAt_affine_zero t k 1
  simp only [one_mul] at dk
  exact dσ.prodMk ((hasDerivAt_tMinus_zero t).prodMk (dk.prodMk (hasDerivAt_affine_zero t z y)))

theorem hasDerivAt_J_zero_lam (t : ℝ) :
    HasDerivAt (fun h => J h t) (2 * c₀ t - deriv lam t * w₀ t / lam t) 0 := by
  have dn := (hasDerivAt_lam t).differentiableAt.hasDerivAt.comp_of_eq 0
    (hasDerivAt_tMinus_zero t) (tMinus_zero t).symm
  have dd := ((hasDerivAt_Aminus_zero t).fun_pow 2).const_mul (lam t)
  apply (dn.fun_div dd (by simp [(lam_pos t).ne'])).congr_deriv
  simp only [comp_apply, tMinus_zero, Aminus_zero, Nat.cast_ofNat, one_pow]
  field_simp [(lam_pos t).ne']
  ring

theorem hasDerivAt_J_zero (t : ℝ) :
    HasDerivAt (fun h => J h t) (3 * c₀ t - deriv w₀ t) 0 := by
  apply (hasDerivAt_J_zero_lam t).congr_deriv
  rw [(hasDerivAt_lam t).deriv, (hasDerivAt_w₀ t).deriv, c₀, w₀]
  field_simp [(lam_pos t).ne']
  unfold lam
  ring

theorem hasDerivAt_J_zero_divergence (y : ℝ) (x : State) :
    HasDerivAt (fun h => J h x.2.1) (c₀ x.2.1 - coordDiv (drift y) x) 0 := by
  apply (hasDerivAt_J_zero x.2.1).congr_deriv
  rw [coordDiv_drift]
  ring

def firstVariation (b : ℕ) (p : Center) (y : ℝ) (x : State) : ℝ :=
  (c₀ x.2.1 - coordDiv (drift y) x) * Ψ b p x - fderiv ℝ (Ψ b p) x (drift y x)

theorem hasDerivAt_pullback_zero (b : ℕ) (p : Center) (y : ℝ) (x : State) :
    HasDerivAt (fun h => J h x.2.1 * Ψ b p (ℐ y h x)) (firstVariation b p y x) 0 := by
  have hd := ((Ψ_contDiff b p).differentiable (by norm_num) x).hasFDerivAt
  have dΨ := hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_ℐ_zero y x) (ℐ_zero y x).symm
  apply ((hasDerivAt_J_zero_divergence y x).fun_mul dΨ).congr_deriv
  simp only [firstVariation, comp_apply, ℐ_zero, J_zero, one_mul, map_neg, sub_eq_add_neg]

theorem continuous_drift (y : ℝ) : Continuous (drift y) := by
  unfold drift c₀ w₀ lam
  fun_prop (disch := intro x; exact (lam_pos _).ne')

theorem continuous_firstVariation (b : ℕ) (p : Center) (y : ℝ) :
    Continuous (firstVariation b p y) := by
  have hc : Continuous (fun x : State => c₀ x.2.1 - coordDiv (drift y) x) := by
    simp only [coordDiv_drift, fun t => (hasDerivAt_w₀ t).deriv, c₀, lam]
    fun_prop (disch := intro x; exact (lam_pos _).ne')
  have hd := (Ψ_contDiff b p).continuous_fderiv (by norm_num)
  exact (hc.mul (Ψ_contDiff b p).continuous).sub (hd.clm_apply (continuous_drift y))

variable {b : ℕ} {p : Center} {y V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem firstVariation_support : support (firstVariation b p y) ⊆ support (Ψ b p) := by
  intro x hx he
  have hmin : IsLocalMin (Ψ b p) x :=
    Filter.Eventually.of_forall fun u => he.le.trans (Ψ_nonneg b p u)
  exact hx (by simp [firstVariation, he, hmin.fderiv_eq_zero])

theorem integrable_valueAt_mul_firstVariation (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (y : ℝ) :
    Integrable (fun x => valueAt Q x * firstVariation b p y x) := by
  have hs : support (firstVariation b p y) ⊆ enlargedBox b p :=
    firstVariation_support.trans (Ψ_support.trans testBox_subset_enlargedBox)
  apply (integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_right (valueAt Q) _).trans hs)).mp
  exact ((integrableOn_valueAt hq).mono_set (enlargedBox_subset_valueBox hb hp)).mul_continuousOn
    (continuous_firstVariation b p y).continuousOn (isCompact_enlargedBox b p)

theorem integral_mul_firstVariation_eq_setIntegral {s : Set State}
    (hs : support (Ψ b p) ⊆ s) (y : ℝ) (F : State → ℝ) :
    (∫ x, F x * firstVariation b p y x) = ∫ x in s, F x * firstVariation b p y x := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  exact mul_eq_zero_of_right _ (notMem_support.mp fun h => hx (hs (firstVariation_support h)))

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
