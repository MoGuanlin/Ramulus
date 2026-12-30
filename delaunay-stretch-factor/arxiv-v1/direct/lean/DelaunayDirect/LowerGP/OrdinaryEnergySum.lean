module

public import DelaunayDirect.LowerGP.OrdinaryEnergy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Finset Real OrdinaryStep

variable {R : ODERootData} {B : OrdinaryRun R} {ℓ₀ : ℝ} {n : ℕ}

namespace OrdinaryRun

def energyCoeff (B : OrdinaryRun R) (i : ℕ) : ℝ :=
  ODE.c (R.sigma (B.phase i)) * sin (B.phase i)

namespace Valid

variable (V : B.Valid ℓ₀)
include V

theorem c_strictMonoOn :
    StrictMonoOn (fun i => ODE.c (R.sigma (B.phase i))) (Set.Iic B.stop) := by
  intro i hi j hj hij
  dsimp only
  rw [← cos_param, ← cos_param]
  exact cos_lt_cos_of_nonneg_of_le_pi_div_two (V.ordinaryStep hj).param_mem.1.le
    (V.ordinaryStep hi).param_mem.2.le (V.param_strictAntiOn hi hj hij)

theorem abs_energyCoeff_sub_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ B.stop) :
    |B.energyCoeff j - B.energyCoeff i| ≤
      (ODE.c (R.sigma (B.phase j)) - ODE.c (R.sigma (B.phase i))) +
        (B.phase j - B.phase i) := by
  have hi := hij.trans hj
  have hc := sub_nonneg.mpr (V.c_strictMonoOn.monotoneOn hi hj hij)
  have hz := sub_nonneg.mpr (V.phase_strictMonoOn.monotoneOn hi hj hij)
  rw [energyCoeff, energyCoeff]
  refine (abs_sub_le _ (ODE.c (R.sigma (B.phase i)) * sin (B.phase j)) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hc]
  refine add_le_add (mul_le_of_le_one_right hc (abs_sin_le_one _)) ?_
  rw [← cos_param]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
    ((abs_sin_sub_sin_le _ _).trans_eq (abs_of_nonneg hz))

theorem energyCoeff_variation_le (hn : n ≤ B.stop) :
    prefixVariation B.energyCoeff n ≤
      (ODE.c (R.sigma (B.phase (n - 1))) - ODE.c (R.sigma B.z₀)) +
        (B.phase (n - 1) - B.z₀) := by
  rw [← B.phase_zero, ← sum_range_sub (fun i => ODE.c (R.sigma (B.phase i))) (n - 1),
    ← sum_range_sub B.phase (n - 1), ← sum_add_distrib]
  refine sum_le_sum fun i hi => V.abs_energyCoeff_sub_le (Nat.le_succ i) ?_
  exact (mem_range.mp hi).trans_le ((Nat.sub_le n 1).trans hn)

theorem energyCoeff_endpoints_variation_le (hn : n ≤ B.stop) :
    |B.energyCoeff (n - 1)| + |B.energyCoeff 0| + prefixVariation B.energyCoeff n ≤ 2 := by
  have hf : |B.energyCoeff 0| ≤ ODE.c (R.sigma B.z₀) := by
    have hc := ODE.c_pos (R.abs_sigma_lt V.initial.phase)
    rw [energyCoeff, phase_zero, abs_mul, abs_of_pos hc]
    exact mul_le_of_le_one_right hc.le (abs_sin_le_one _)
  have hl : |B.energyCoeff (n - 1)| ≤ -B.phase (n - 1) := by
    have hz := (V.phase_mem ((Nat.sub_le n 1).trans hn)).2.trans_lt R.phase_order.2.2.2
    rw [energyCoeff, ← cos_param, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
      (abs_sin_le_abs.trans_eq (abs_of_neg hz))
  refine (add_le_add (add_le_add hl hf) (V.energyCoeff_variation_le hn)).trans ?_
  rw [← cos_param R (B.phase (n - 1))]
  linarith only [cos_le_one (param R (B.phase (n - 1))), V.phase₀.1, R.D_mem.2]

end Valid

def energyDriftBound (R : ODERootData) (ℓ₀ z₀ A : ℝ) : ℝ :=
  3 * R.U_star / 2 + boundaryLengthBound R z₀ * energyErrorBound R ℓ₀ z₀ A

end OrdinaryRun

namespace OrdinaryPath

open OrdinaryRun

variable (W : OrdinaryPath B) (V : B.Valid ℓ₀)
include V

theorem abs_sum_energyCoeff_mul_slack_inc_le (hn : n ≤ B.stop) :
    |∑ i ∈ range n, B.energyCoeff i * (W.slack (i + 1) - W.slack i)| ≤ 3 * B.h := by
  refine (W.abs_sum_mul_slack_inc_le_endpoints V hn B.energyCoeff).trans ?_
  exact (mul_le_mul_of_nonneg_left (V.energyCoeff_endpoints_variation_le hn)
    (half_pos (mul_pos zero_lt_three V.mesh.1)).le).trans_eq (div_mul_cancel₀ _ two_ne_zero)

variable {A : ℝ} (h₀ : |W.θ₀ - B.z₀| ≤ A * B.h)
include h₀

theorem abs_energy_change_le (hn : n ≤ B.stop) :
    |W.energyAt n - W.energyAt 0| ≤
      3 * R.U_star / 2 * B.h + n * (energyErrorBound R ℓ₀ B.z₀ A * B.h ^ 2) := by
  refine abs_sub_le_of_inc_error W.energyAt
    (fun i => R.U_star / 2 * (B.energyCoeff i * (W.slack (i + 1) - W.slack i))) ?_
    (fun _ hi => W.abs_energy_inc_error_le_mesh_sq V h₀ (hi.trans_le hn))
  rw [← mul_sum, abs_mul, abs_of_pos (half_pos R.price_pos)]
  exact (mul_le_mul_of_nonneg_left (W.abs_sum_energyCoeff_mul_slack_inc_le V hn)
    (half_pos R.price_pos).le).trans_eq (by ring)

theorem abs_energy_change_le_mesh (hn : n ≤ B.stop) :
    |W.energyAt n - W.energyAt 0| ≤ energyDriftBound R ℓ₀ B.z₀ A * B.h := by
  rw [energyDriftBound, add_mul]
  refine (W.abs_energy_change_le V h₀ hn).trans (add_le_add le_rfl ?_)
  calc
    _ = n * B.h * energyErrorBound R ℓ₀ B.z₀ A * B.h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (V.count_mul_mesh_le hn) (W.energyErrorBound_pos V h₀).le) V.mesh.1.le

end OrdinaryPath

end DelaunayDirect.LowerGP
