module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real

def d (x : ℝ) : ℝ := √(1 - x ^ 2)

def F (U θ x : ℝ) : ℝ := (1 - U * x * cos θ) / d x + U * d x * sin θ

def H (U θ x : ℝ) : ℝ := 1 + 2 * x ^ 2 - U * (3 * x * cos θ + (1 - x ^ 2) * sin θ)

def G (U θ x : ℝ) : ℝ := (1 - x ^ 2) * (1 - U * (x * cos θ + sin θ)) / H U θ x

def Fx (U θ x : ℝ) : ℝ := (x - U * cos θ - U * x * (1 - x ^ 2) * sin θ) / d x ^ 3

def Fθ (U θ x : ℝ) : ℝ := U * x * sin θ / d x + U * d x * cos θ

def Fxθ (U θ x : ℝ) : ℝ := (U * sin θ - U * x * (1 - x ^ 2) * cos θ) / d x ^ 3

def f (U : ℝ) (σ : ℝ → ℝ) (θ : ℝ) : ℝ := F U θ (σ θ) - σ θ * Fx U θ (σ θ)

def SolvesAt (U : ℝ) (σ : ℝ → ℝ) (θ : ℝ) : Prop :=
  σ θ ∈ Set.Ioo 0 1 ∧ H U θ (σ θ) < 0 ∧ HasDerivAt σ (G U θ (σ θ)) θ

variable {x : ℝ}

theorem radicand_pos (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - x ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide : 2 ≠ 0))

theorem d_pos (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < d x := sqrt_pos.mpr (radicand_pos hx)

theorem d_sq (hx : x ∈ Set.Ioo (0 : ℝ) 1) : d x ^ 2 = 1 - x ^ 2 :=
  sq_sqrt (radicand_pos hx).le

theorem hasDerivAt_d (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt d (-x / d x) x := by
  refine (((hasDerivAt_pow 2 x).const_sub 1).sqrt (radicand_pos hx).ne').congr_deriv ?_
  norm_num [d]
  ring

section Variation

variable {a b : ℝ → ℝ} {a' b' z : ℝ} (U : ℝ) (ha : HasDerivAt a a' z)
  (hb : HasDerivAt b b' z) (hx : b z ∈ Set.Ioo (0 : ℝ) 1)
include ha hb hx

theorem hasDerivAt_F_comp :
    HasDerivAt (fun r => F U (a r) (b r))
      (Fθ U (a z) (b z) * a' + Fx U (a z) (b z) * b') z := by
  have hd := (hasDerivAt_d hx).comp z hb
  refine (((((hb.const_mul U).mul ha.cos).const_sub 1).div hd (d_pos hx).ne').add
    ((hd.const_mul U).mul ha.sin)).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, Fθ, Fx]
  field_simp [(d_pos hx).ne']
  rw [d_sq hx]
  ring

theorem hasDerivAt_Fx_comp :
    HasDerivAt (fun r => Fx U (a r) (b r))
      (Fxθ U (a z) (b z) * a' + H U (a z) (b z) / d (b z) ^ 5 * b') z := by
  have hd := (hasDerivAt_d hx).comp z hb
  have hn := (hb.sub (ha.cos.const_mul U)).sub
    (((hb.const_mul U).mul ((hb.pow 2).const_sub 1)).mul ha.sin)
  refine (hn.div (hd.pow 3) (pow_ne_zero _ (d_pos hx).ne')).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Fxθ, H]
  norm_num
  field_simp [(d_pos hx).ne']
  rw [d_sq hx]
  ring

end Variation

theorem hasDerivAt_F (U θ : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (F U θ) (Fx U θ x) x := by
  simpa only [mul_zero, zero_add, mul_one] using
    hasDerivAt_F_comp U (hasDerivAt_const x θ) (hasDerivAt_id' x) hx

theorem hasDerivAt_Fx (U θ : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (Fx U θ) (H U θ x / d x ^ 5) x := by
  simpa only [mul_zero, zero_add, mul_one] using
    hasDerivAt_Fx_comp U (hasDerivAt_const x θ) (hasDerivAt_id' x) hx

theorem characteristic_identity (U θ : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hH : H U θ x ≠ 0) :
    Fθ U θ x - x * Fxθ U θ x + Fx U θ x = x * (H U θ x / d x ^ 5 * G U θ x) := by
  unfold Fθ Fxθ Fx G
  field_simp [hH, (d_pos hx).ne']
  rw [d_sq hx]
  ring

variable {U θ : ℝ} {σ : ℝ → ℝ}

theorem SolvesAt.hasDerivAt_f (h : SolvesAt U σ θ) :
    HasDerivAt (f U σ) (-Fx U θ (σ θ)) θ := by
  have hF := hasDerivAt_F_comp U (hasDerivAt_id' θ) h.2.2 h.1
  have hFx := hasDerivAt_Fx_comp U (hasDerivAt_id' θ) h.2.2 h.1
  refine (hF.sub (h.2.2.mul hFx)).congr_deriv ?_
  linear_combination characteristic_identity U θ h.1 h.2.1.ne

theorem SolvesAt.tangent_eq (h : SolvesAt U σ θ) :
    f U σ θ - σ θ * deriv (f U σ) θ = F U θ (σ θ) := by
  rw [h.hasDerivAt_f.deriv, f, mul_neg, sub_neg_eq_add, sub_add_cancel]

open scoped Topology

theorem hasDerivAt_deriv_f (h : ∀ᶠ r in 𝓝 θ, SolvesAt U σ r) :
    HasDerivAt (deriv (f U σ)) ((deriv (f U σ) θ - Fθ U θ (σ θ)) / σ θ) θ := by
  have hθ := h.self_of_nhds
  have hFx := hasDerivAt_Fx_comp U (hasDerivAt_id' θ) hθ.2.2 hθ.1
  refine (hFx.neg.congr_of_eventuallyEq (h.mono fun _ hr => hr.hasDerivAt_f.deriv)).congr_deriv ?_
  rw [hθ.hasDerivAt_f.deriv, eq_div_iff hθ.1.1.ne']
  linear_combination characteristic_identity U θ hθ.1 hθ.2.1.ne

end DelaunayStretch.Calibration
