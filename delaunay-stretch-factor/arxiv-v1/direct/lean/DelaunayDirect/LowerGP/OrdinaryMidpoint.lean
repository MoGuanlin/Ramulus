module

public import DelaunayDirect.LowerGP.OrdinaryAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real

theorem cos_direction {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (m : Side) (θ a d : ℝ) :
    cos (direction m θ ν a d) =
      sin (a - d) * cos θ - m.sign * cos (a - d) * sin θ := by
  have hx := congrArg (fun v : Point => v 0) (displacement_direction hν m 1 θ a d)
  simpa [displacement, frame] using hx

theorem abs_direction_sub_le {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (m : Side) (θ z a d : ℝ) :
    |direction m θ ν a d - direction m z ν a 0| ≤ |θ - z| + |d| := by
  have hv : |ν| = 1 := by rcases hν with rfl | rfl <;> simp
  rw [direction, direction, ← mul_sub, abs_mul, hv, one_mul, add_sub_add_comm,
    ← mul_sub, add_zero, add_sub_cancel_left]
  simpa only [abs_mul, Side.abs_sign, one_mul] using abs_add_le (θ - z) (m.sign * d)

namespace OrdinaryStep

theorem abs_c_mul_sin_le (R : ODERootData) (z : ℝ) :
    |ODE.c (R.sigma z) * sin z| ≤ 1 := by
  rw [← cos_param, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_sin_le_one _)

variable {R : ODERootData} {h ℓ L z : ℝ} (S : OrdinaryStep R h ℓ L z)
local notation "η" => h / ℓ
local notation "x" => R.sigma z
local notation "c" => ODE.c x
local notation "a" => param R z
local notation "d" => turn h L a
include S

theorem abs_cos_direction_error_le {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (m : Side) (θ : ℝ) :
    |cos (direction m θ ν a d) - (x * cos z - m.sign * c * sin z)| ≤
      |θ - z| + 2 * η := by
  have he := cos_direction hν m z a 0
  rw [sub_zero, S.sin_param, cos_param] at he
  rw [← he]
  refine (abs_cos_sub_cos_le _ _).trans ((abs_direction_sub_le hν m θ z a d).trans ?_)
  rw [abs_of_pos S.step.turn_pos]
  exact add_le_add le_rfl S.turn_le

theorem abs_loss_error_le : |loss h L a - h * c| ≤ h * η := by
  rw [← cos_param, abs_of_nonneg S.loss_error_mem.1]
  exact S.loss_error_mem.2

theorem abs_weighted_loss_error_le :
    |c * sin z * (loss h L a - h * c)| ≤ h * η := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_c_mul_sin_le R z)).trans S.abs_loss_error_le

end OrdinaryStep

namespace OrdinaryRun

def midXErrorBound (R : ODERootData) (ℓ₀ z₀ A : ℝ) : ℝ :=
  (A + angleDriftBound R ℓ₀ z₀ + 3 / scale R ℓ₀ z₀) / 2

end OrdinaryRun

namespace OrdinaryPath

open OrdinaryStep OrdinaryRun

variable {R : ODERootData} {B : OrdinaryRun R} (W : OrdinaryPath B) (i : ℕ)
local notation "z" => B.phase i
local notation "x" => R.sigma z
local notation "c" => ODE.c x
local notation "a" => param R z
local notation "d" => turn B.h (B.length i) a
local notation "τ" => Side.sign (W.move i)
local notation "ΔX" => Ends.midX (W.points (i + 1)) - Ends.midX (W.points i)
local notation "Δr" => W.slack (i + 1) - W.slack i

theorem midX_inc_error_eq :
    ΔX - (B.h / 2 * (x * cos z - c ^ 2 * sin z) - 1 / 2 * c * sin z * Δr) =
      B.h / 2 * (cos (W.bearing i) - (x * cos z - τ * c * sin z)) -
        c * sin z * (loss B.h (B.length i) a - B.h * c) / 2 := by
  rw [W.midX_inc, W.slack_inc]
  ring

variable {i} {ℓ₀ : ℝ} (V : B.Valid ℓ₀)
local notation "η" => B.h / scale R ℓ₀ B.z₀
include V

theorem abs_midX_inc_error_le (hi : i < B.stop) :
    |ΔX - (B.h / 2 * (x * cos z - c ^ 2 * sin z) - 1 / 2 * c * sin z * Δr)| ≤
      B.h / 2 * (|W.angle i - z| + 3 * η) := by
  have S := V.ordinaryStep hi.le
  have hc := S.abs_cos_direction_error_le W.active₀.sign (W.move i) (W.angle i)
  rw [W.midX_inc_error_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (half_pos V.mesh.1), abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hc (half_pos V.mesh.1).le)
    (div_le_div_of_nonneg_right S.abs_weighted_loss_error_le zero_le_two)).trans_eq (by ring)

variable {A : ℝ} (h₀ : |W.θ₀ - B.z₀| ≤ A * B.h)
include h₀

theorem midXErrorBound_pos : 0 < midXErrorBound R ℓ₀ B.z₀ A := by
  have hθ := W.abs_angle_sub_phase_le V h₀ (Nat.zero_le B.stop)
  have hA := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hθ) V.mesh.1
  exact half_pos (add_pos_of_nonneg_of_pos hA (div_pos (by norm_num) V.initial.scale_pos))

theorem abs_midX_inc_error_le_mesh_sq (hi : i < B.stop) :
    |ΔX - (B.h / 2 * (x * cos z - c ^ 2 * sin z) - 1 / 2 * c * sin z * Δr)| ≤
      midXErrorBound R ℓ₀ B.z₀ A * B.h ^ 2 := by
  refine (W.abs_midX_inc_error_le V hi).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (W.abs_angle_sub_phase_le V h₀ hi.le)
    (le_refl (3 * η))) (half_pos V.mesh.1).le).trans_eq ?_
  unfold midXErrorBound
  ring

end OrdinaryPath

end DelaunayDirect.LowerGP
