module

public import DelaunayDirect.LowerGP.InitialEstimates
public import DelaunayDirect.LowerGP.OrdinaryPotential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real

theorem energy_sub_energy (R : ODERootData) (M X L z M' X' L' z' : ℝ) :
    energy R M' X' L' z' - energy R M X L z =
      (M' - M) - R.U_star * (X' - X) + (L' / 2 * R.f z' - L / 2 * R.f z) := by
  rw [energy, energy, add_sub_add_comm, sub_sub_sub_comm, ← mul_sub]

namespace OrdinaryStep

variable (U z : ℝ) {x : ℝ}
local notation "c" => ODE.c x
local notation "F" => ODE.F U z x

theorem c_mul_F (hx : |x| < 1) :
    c * F = 1 - U * x * cos z + U * c ^ 2 * sin z := by
  rw [ODE.F, mul_add, mul_div_cancel₀ _ (ODE.c_pos hx).ne']
  ring

theorem energy_main_terms (h Δr : ℝ) (hx : |x| < 1) :
    h / 2 - U * (h / 2 * (x * cos z - c ^ 2 * sin z) - 1 / 2 * c * sin z * Δr) -
      h * c / 2 * F = U / 2 * (c * sin z * Δr) := by
  linear_combination -(h / 2) * c_mul_F U z hx

end OrdinaryStep

namespace OrdinaryRun

def energyErrorBound (R : ODERootData) (ℓ₀ z₀ A : ℝ) : ℝ :=
  potentialErrorBound R / scale R ℓ₀ z₀ + R.U_star * midXErrorBound R ℓ₀ z₀ A

end OrdinaryRun

namespace OrdinaryPath

open OrdinaryRun

variable {R : ODERootData} {B : OrdinaryRun R} (W : OrdinaryPath B)

def energyAt (i : ℕ) : ℝ :=
  energy R (W.labels i).mean (W.points i).midX (B.length i) (B.phase i)

@[simp] theorem energyAt_zero :
    W.energyAt 0 = energy R W.H₀.mean W.P₀.midX B.L₀ B.z₀ := rfl

variable (i : ℕ)
local notation "U" => R.U_star
local notation "z" => B.phase i
local notation "x" => R.sigma z
local notation "c" => ODE.c x
local notation "F" => ODE.F U z x
local notation "ΔE" => W.energyAt (i + 1) - W.energyAt i
local notation "ΔX" => Ends.midX (W.points (i + 1)) - Ends.midX (W.points i)
local notation "Δr" => W.slack (i + 1) - W.slack i
local notation "ΔP" => B.length (i + 1) / 2 * R.f (B.phase (i + 1)) -
  B.length i / 2 * R.f z
local notation "ΔX₀" => B.h / 2 * (x * cos z - c ^ 2 * sin z) - 1 / 2 * c * sin z * Δr

theorem energy_inc : ΔE = B.h / 2 - U * ΔX + ΔP := by
  rw [energyAt, energyAt, energy_sub_energy, W.mean_inc]

variable {i} {ℓ₀ : ℝ} (V : B.Valid ℓ₀)
local notation "ℓ₁" => scale R ℓ₀ B.z₀
include V

theorem energy_inc_error_eq (hi : i ≤ B.stop) :
    ΔE - U / 2 * (c * sin z * Δr) =
      (ΔP + B.h * c / 2 * F) - U * (ΔX - ΔX₀) := by
  rw [W.energy_inc, ← OrdinaryStep.energy_main_terms U z B.h Δr
    (R.abs_sigma_lt (V.ordinaryStep hi).phase)]
  ring

theorem abs_energy_inc_error_le_of_midX (hi : i < B.stop) {E : ℝ}
    (hX : |ΔX - ΔX₀| ≤ E) :
    |ΔE - U / 2 * (c * sin z * Δr)| ≤ potentialErrorBound R * B.h ^ 2 / ℓ₁ + U * E := by
  rw [W.energy_inc_error_eq V hi.le]
  refine (abs_sub _ _).trans (add_le_add (V.abs_potential_inc_error_le hi) ?_)
  rw [abs_mul, abs_of_pos R.price_pos]
  exact mul_le_mul_of_nonneg_left hX R.price_pos.le

variable {A : ℝ} (h₀ : |W.θ₀ - B.z₀| ≤ A * B.h)
include h₀

theorem energyErrorBound_pos : 0 < energyErrorBound R ℓ₀ B.z₀ A :=
  add_pos (div_pos (potentialErrorBound_pos R) V.initial.scale_pos)
    (mul_pos R.price_pos (W.midXErrorBound_pos V h₀))

theorem abs_energy_inc_error_le_mesh_sq (hi : i < B.stop) :
    |ΔE - U / 2 * (c * sin z * Δr)| ≤ energyErrorBound R ℓ₀ B.z₀ A * B.h ^ 2 := by
  refine (W.abs_energy_inc_error_le_of_midX V hi
    (W.abs_midX_inc_error_le_mesh_sq V h₀ hi)).trans_eq ?_
  rw [energyErrorBound, add_mul, div_mul_eq_mul_div, mul_assoc]

end OrdinaryPath

end DelaunayDirect.LowerGP
