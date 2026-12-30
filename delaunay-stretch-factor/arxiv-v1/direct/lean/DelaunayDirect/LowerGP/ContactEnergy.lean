module

public import DelaunayDirect.LowerGP.ContactExchange
public import DelaunayDirect.LowerGP.OrdinaryEnergySum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real

theorem Ends.Active.midX_eq_add {P : Ends Point} {L θ ν : ℝ} (E : P.Active L θ ν) :
    P.midX = P.A 0 + L / 2 * sin θ := by
  have hx := congrArg (fun v : Point => v 0) E.vector
  simp at hx
  rw [Ends.midX_eq]
  linarith only [hx]

namespace ContactFan

variable {R : ODERootData} {B : OrdinaryRun R} (W : OrdinaryPath B) {ℓ₀ : ℝ}
local notation "j" => stop W
local notation "θ" => W.angle B.stop
local notation "a" => arcsin R.s
local notation "b" => arcsin R.t_star
local notation "u" => a - j * d B
local notation "v₀" => (R.s + R.t_star)
local notation "U" => R.U_star
local notation "zₑ" => B.phase B.stop
local notation "ΔX" => Ends.midX (outPoints W) - Ends.midX (W.points B.stop)
local notation "ΔM" => Ends.mean (outLabels W) - Ends.mean (W.labels B.stop)

theorem half_length_in (B : OrdinaryRun R) : B.length B.stop / 2 = radius B * R.s := by
  rw [radius, div_mul_eq_div_div,
    div_mul_cancel₀ _ (R.control_order.1.trans R.control_order.2.1).ne']

theorem half_length_out : length B j / 2 = radius B * sin u := by
  rw [length_eq_radius_mul_sin, mul_assoc, mul_div_cancel_left₀ _ two_ne_zero]

theorem mean_inc : ΔM = j * B.h / 2 := by
  rw [outLabels, Ends.mean_exchange]
  simp only [Ends.mean, labels]
  ring

def outEnergy : ℝ :=
  energy R (outLabels W).mean (outPoints W).midX (length B j) R.q

local notation "ΔE" => outEnergy W - W.energyAt B.stop
local notation "Δx" => cos u * cos (outAngle W) - cos a * cos θ
local notation "x₀" => cos b * cos R.q - cos a * cos R.p
local notation "ΔP" => sin u * R.f R.q - R.s * R.f zₑ
local notation "P₀" => R.t_star * R.f R.q - R.s * R.f R.p

theorem balance_eq_zero : v₀ - U * x₀ + P₀ = 0 := by
  have he : v₀ = a - b := by linarith only [param_sub_root R]
  rw [he, cos_arcsin, cos_arcsin, ← add_sub_assoc]
  exact R.balance

private theorem abs_cos_mul_cos_sub_le (x y z w : ℝ) :
    |cos x * cos y - cos z * cos w| ≤ |x - z| + |y - w| := by
  refine (abs_sub_le _ (cos z * cos y) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  exact add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_sub_cos_le _ _))
    ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_sub_cos_le _ _))

def energyDriftBound (R : ODERootData) (ℓ₀ z₀ A : ℝ) : ℝ :=
  let ℓ := OrdinaryRun.scale R ℓ₀ z₀
  1 / R.s * ((56 + phaseBound R R.slope) / ℓ +
    R.U_star * (2 * (A + OrdinaryRun.angleDriftBound R ℓ₀ z₀) + 12 / ℓ))

section

variable (V : B.Valid ℓ₀)
local notation "ℓ₁" => OrdinaryRun.scale R ℓ₀ B.z₀
local notation "η" => B.h / ℓ₁
include V

theorem midX_inc_sin :
    ΔX = radius B * (sin u * sin (θ + j * d B) - sin a * sin θ) := by
  rw [outPoints, Ends.midX_exchange, (active W V le_rfl).midX_eq_add,
    (W.active V le_rfl).midX_eq_add, fixed_A, half_length_out, half_length_in, sin_param]
  ring

theorem midX_inc_cos :
    ΔX = radius B * (cos u * cos (θ + j * d B) - cos a * cos θ) := by
  have hc : cos (u + (θ + j * d B)) = cos (a + θ) := congrArg cos (by ring)
  rw [cos_add, cos_add a θ] at hc
  rw [midX_inc_sin W V]
  congr 1
  linarith only [hc]

theorem mean_inc_eq_radius : ΔM = radius B * j * sin (d B) := by
  rw [mean_inc, mesh_eq V]
  ring

theorem energy_inc : ΔE = radius B * (j * sin (d B) - U * Δx + ΔP) := by
  rw [outEnergy, OrdinaryPath.energyAt, energy_sub_energy, mean_inc_eq_radius W V,
    midX_inc_cos W V, half_length_out, half_length_in, outAngle, cos_neg]
  ring

theorem energy_inc_error_eq :
    ΔE = radius B * ((j * sin (d B) - v₀) - U * (Δx - x₀) + (ΔP - P₀)) := by
  rw [energy_inc W V]
  congr 1
  linear_combination balance_eq_zero (R := R)

variable (hsmall : 3 * (B.h / OrdinaryRun.scale R ℓ₀ B.z₀) ≤ arcsin R.t_star)
include hsmall

theorem nextPath_energyAt_zero : (nextPath W V hsmall).energyAt 0 = outEnergy W := rfl

theorem abs_mul_sin_sub_root_le : |j * sin (d B) - v₀| ≤ 6 * η := by
  obtain ⟨hl, hu⟩ := mul_sub_sin_mem V (angle_mem W V).2.le
  have hη := div_pos V.mesh.1 V.initial.scale_pos
  have hd : j * (d B - sin (d B)) ≤ η :=
    hu.trans (by linarith only [hη, mul_lt_mul_of_pos_right V.mesh_ratio_lt hη])
  refine (abs_sub_le _ (j * d B) _).trans ?_
  rw [abs_sub_comm (j * sin (d B)), ← mul_sub, abs_of_nonneg hl]
  exact (add_le_add hd (abs_angle_sub_root_lt W V hsmall).le).trans_eq (by ring)

theorem abs_potential_factor_sub_le :
    |ΔP - P₀| ≤ (50 + phaseBound R R.slope) * η := by
  have hf := abs_f_sub_le R.p_mem (V.ordinaryStep le_rfl).phase
  rw [abs_sub_comm zₑ, abs_of_nonneg V.gap_mem.1] at hf
  rw [sub_sub_sub_comm, ← sub_mul, ← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have ht := (abs_sin_sub_t_lt W V hsmall).le
  have hout := mul_le_mul ht V.cert.abs_f_q_lt.le (abs_nonneg _) ((abs_nonneg _).trans ht)
  have hin := (mul_le_of_le_one_left (abs_nonneg _) R.controls_abs.1.le).trans
    (hf.trans (mul_le_mul_of_nonneg_left V.gap_mem.2.le (phaseBound_pos _ _).le))
  exact (add_le_add hout hin).trans_eq (by ring)

variable {A : ℝ} (h₀ : |W.θ₀ - B.z₀| ≤ A * B.h)
include h₀

theorem abs_midX_factor_sub_le :
    |Δx - x₀| ≤ (2 * (A + OrdinaryRun.angleDriftBound R ℓ₀ B.z₀) + 12 / ℓ₁) * B.h := by
  have hu := abs_precedingAngle_sub_lt W V hsmall
  rw [precedingAngle_eq W V] at hu
  have hout := (abs_cos_mul_cos_sub_le u (outAngle W) b R.q).trans
    (add_le_add hu.le (abs_outAngle_sub_q_lt W V hsmall h₀).le)
  have hin := abs_cos_mul_cos_sub_le a θ a R.p
  rw [sub_self, abs_zero, zero_add] at hin
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add hout
    (hin.trans (W.abs_angle_stop_sub_p_lt V h₀).le)).trans_eq ?_)
  ring

theorem abs_energy_change_le : |ΔE| ≤ energyDriftBound R ℓ₀ B.z₀ A * B.h := by
  have hm := abs_mul_sin_sub_root_le W V hsmall
  have hp := abs_potential_factor_sub_le W V hsmall
  have hx := (abs_mul U (Δx - x₀)).trans_le
    (mul_le_mul_of_nonneg_left (abs_midX_factor_sub_le W V hsmall h₀) (abs_nonneg _))
  rw [abs_of_pos R.price_pos] at hx
  have he := (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hm hx)) hp)
  rw [energy_inc_error_eq W V, abs_mul, abs_of_pos (radius_pos V)]
  refine (mul_le_mul (radius_mem V).2 he (abs_nonneg _)
    ((radius_pos V).le.trans (radius_mem V).2)).trans_eq ?_
  rw [energyDriftBound]
  ring

theorem abs_outEnergy_sub_entry_le :
    |outEnergy W - W.energyAt 0| ≤
      (energyDriftBound R ℓ₀ B.z₀ A + OrdinaryRun.energyDriftBound R ℓ₀ B.z₀ A) * B.h := by
  rw [add_mul]
  exact (abs_sub_le _ (W.energyAt B.stop) _).trans (add_le_add
    (abs_energy_change_le W V hsmall h₀) (W.abs_energy_change_le_mesh V h₀ le_rfl))

end

end ContactFan

end DelaunayDirect.LowerGP
