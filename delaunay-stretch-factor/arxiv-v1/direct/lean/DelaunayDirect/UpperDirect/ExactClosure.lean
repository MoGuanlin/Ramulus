module

public import DelaunayDirect.UpperDirect.ReadingCorner
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set MeasureTheory Filter
open scoped Topology

namespace SaturatedPrice

def Candidate (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  V ∈ Icc (1 : ℝ) 2 ∧
  LocallyLipschitzOn (Ioo 0 π ×ˢ Icc (-1) 1) (Function.uncurry w) ∧
  (∀ r ∈ Icc (-1 : ℝ) 1, AntitoneOn (fun a => w a r) (Ioo 0 π)) ∧
  ∀ a ∈ Ioo 0 π, w a (-1) = -1 ∧ w a 1 = 1 ∧
    ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |slope (w a) r s| ≤ V

def Differential (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
    DifferentiableAt ℝ (fun b => w b p.2) p.1 ∧ DifferentiableAt ℝ (w p.1) p.2 ∧
    0 ≤ V ^ 2 - deriv (w p.1) p.2 ^ 2 ∧
    1 - cos p.1 * w p.1 p.2 - sin p.1 * deriv (fun b => w b p.2) p.1 +
      cos p.1 * (p.2 - cos p.1) * deriv (w p.1) p.2 ≤
    sin p.1 * (1 - cos p.1 * p.2) * √(V ^ 2 - deriv (w p.1) p.2 ^ 2)

def Corner (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ∈ Ioo 0 π, ∀ b ∈ Ioo a π, b - sin b = a + sin a →
    ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      sin a * (1 + w a (-r)) + sin b * (1 - w b s) ≤
        V * √(ProfileMatch.cornerRadicand a b r s)

def Passes (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  Candidate V w ∧ Differential V w ∧ Corner V w

theorem Passes.price_mem {V : ℝ} {w : ℝ → ℝ → ℝ} (hw : Passes V w) : V ∈ Icc (1 : ℝ) 2 :=
  hw.1.1

end SaturatedPrice

namespace DirectUpperNumericCert

open SaturatedPrice

variable {R : ODERootData} (C : DirectUpperNumericCert R)
include C

theorem w_passes : Passes R.U_star R.w := by
  refine ⟨C.w_regularity, ?_, fun _ ha _ hb hm _ hr _ hs => C.w_saturated_corner ha hb hm hr hs⟩
  exact (C.w_partials_ae.and C.w_saturated_differential_ae).mono
    fun _ ⟨⟨_, ha, hr, hp⟩, hd⟩ => ⟨ha, hr, hp.le, hd⟩

end DirectUpperNumericCert

namespace SaturatedPrice

def kappa (M : ℕ) : ℝ := sin (π / M) / (π / M)

variable {M j : ℕ} {V P d : ℝ}

theorem kappa_lower (hM : 3 ≤ M) : 1 - (π / M) ^ 2 / 6 ≤ kappa M := by
  have h : 0 < π / M := div_pos pi_pos (Nat.cast_pos.mpr (by omega))
  rw [kappa, le_div_iff₀ h]
  linarith only [sin_gt_sub_cube h]

theorem kappa_mem (hM : 3 ≤ M) : kappa M ∈ Icc (2 / 3 : ℝ) 1 := by
  have hm : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M : ℝ) := by linarith only [hm]
  have hy := div_pos pi_pos hp
  have hu : π / M ≤ 4 / 3 := (div_le_iff₀ hp).mpr (by linarith only [pi_lt_four, hm])
  refine ⟨le_trans ?_ (kappa_lower hM), (div_le_one hy).mpr (sin_le hy.le)⟩
  linarith only [pow_le_pow_left₀ hy.le hu 2]

theorem inv_kappa_sub_one_mem (hM : 3 ≤ M) :
    (kappa M)⁻¹ - 1 ∈ Icc (0 : ℝ) ((π / M) ^ 2 / 4) := by
  obtain ⟨hl, hu⟩ := kappa_mem hM
  have hp : 0 < kappa M := lt_of_lt_of_le (by norm_num) hl
  refine ⟨sub_nonneg.mpr ((one_le_inv₀ hp).mpr hu), ?_⟩
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  linarith only [kappa_lower hM, mul_le_mul_of_nonneg_left hl (sq_nonneg (π / M))]

theorem tendsto_inv_kappa_sub_one :
    Tendsto (fun M : ℕ => (kappa M)⁻¹ - 1) atTop (𝓝 0) := by
  have h : Tendsto (fun M : ℕ => (π / M) ^ 2 / 4) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat π).pow 2).div_const 4
  exact tendsto_const_nhds.squeeze' h
    ((eventually_ge_atTop 3).mono fun _ hM => (inv_kappa_sub_one_mem hM).1)
    ((eventually_ge_atTop 3).mono fun _ hM => (inv_kappa_sub_one_mem hM).2)

def Selection (P : ℝ) (W : ℕ → ℝ) (T : ℕ → ℕ → Set ℝ) : Prop :=
  ∀ j ≥ 32, ∀ M ≥ 3, ∀ ξ : ℝ, 0 < ξ → ∃ d ∈ T j M, W j - ξ < d ∧ d ≤ P

def UniformEstimate (V : ℝ) (T : ℕ → ℕ → Set ℝ) : Prop :=
  ∀ j ≥ 32, ∀ M ≥ 3, ∀ d ∈ T j M, d ≤ V + (V - 1) * ((kappa M)⁻¹ - 1) * d

variable {W : ℕ → ℝ} {T : ℕ → ℕ → Set ℝ}

theorem level_sub_lt (hV : 1 ≤ V) (hsel : Selection P W T) (hF : UniformEstimate V T)
    (hj : 32 ≤ j) (hM : 3 ≤ M) {ξ : ℝ} (hξ : 0 < ξ) :
    W j - ξ < V + (V - 1) * ((kappa M)⁻¹ - 1) * P := by
  obtain ⟨d, hd, hlo, hhi⟩ := hsel j hj M hM ξ hξ
  have hc := mul_nonneg (sub_nonneg.mpr hV) (inv_kappa_sub_one_mem hM).1
  exact hlo.trans_le ((hF j hj M hM d hd).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hhi hc) V))

theorem level_le_with_error (hV : 1 ≤ V) (hsel : Selection P W T) (hF : UniformEstimate V T)
    (hj : 32 ≤ j) (hM : 3 ≤ M) :
    W j ≤ V + (V - 1) * ((kappa M)⁻¹ - 1) * P :=
  le_of_forall_sub_le fun _ hξ => (level_sub_lt hV hsel hF hj hM hξ).le

theorem level_le (hV : 1 ≤ V) (hsel : Selection P W T) (hF : UniformEstimate V T)
    (hj : 32 ≤ j) : W j ≤ V := by
  have h : Tendsto (fun M : ℕ => V + (V - 1) * ((kappa M)⁻¹ - 1) * P) atTop (𝓝 V) := by
    simpa using ((tendsto_inv_kappa_sub_one.const_mul (V - 1)).mul_const P).const_add V
  exact ge_of_tendsto h ((eventually_ge_atTop 3).mono fun _ hM =>
    level_le_with_error hV hsel hF hj hM)

theorem price_le_of_bracket (hlevel : ∀ j ≥ 32, W j ≤ V)
    (hbracket : ∀ j ≥ 32, P ≤ W j + 3 * (1 / 2 : ℝ) ^ j) : P ≤ V := by
  have hε := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h : Tendsto (fun j : ℕ => V + 3 * (1 / 2 : ℝ) ^ j) atTop (𝓝 V) := by
    simpa using (hε.const_mul 3).const_add V
  exact ge_of_tendsto h ((eventually_ge_atTop 32).mono fun j hj =>
    (hbracket j hj).trans (add_le_add_left (hlevel j hj) _))

theorem price_le_of_finite_estimates (hV : 1 ≤ V)
    (hsel : Selection P W T) (hF : UniformEstimate V T)
    (hbracket : ∀ j ≥ 32, P ≤ W j + 3 * (1 / 2 : ℝ) ^ j) : P ≤ V :=
  price_le_of_bracket (fun _ hj => level_le hV hsel hF hj) hbracket

theorem price_le_of_exists_passing (hw : ∃ w, Passes V w)
    (hsel : Selection P W T) (hF : ∀ w, Passes V w → UniformEstimate V T)
    (hbracket : ∀ j ≥ 32, P ≤ W j + 3 * (1 / 2 : ℝ) ^ j) : P ≤ V := by
  obtain ⟨w, hp⟩ := hw
  exact price_le_of_finite_estimates hp.price_mem.1 hsel (hF w hp) hbracket

end SaturatedPrice

end DelaunayDirect
