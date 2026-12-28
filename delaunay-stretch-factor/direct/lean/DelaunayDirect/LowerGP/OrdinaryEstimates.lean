module

public import DelaunayDirect.LowerGP.OrdinaryStop
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

namespace Step

variable {h L a : ℝ} (S : Step h L a)
local notation "d" => turn h L a
include S

theorem sin_turn : sin d = h * sin a / L :=
  (eq_div_iff S.length_pos.ne').mpr ((mul_comm _ _).trans S.mul_sin_turn)

theorem sin_turn_pos : 0 < sin d := by
  rw [S.sin_turn]
  exact div_pos (mul_pos S.h_pos S.sin_pos) S.length_pos

theorem sin_turn_le : sin d ≤ h / L := by
  rw [S.sin_turn]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right S.h_pos.le (sin_le_one a))
    S.length_pos.le

theorem turn_le_two_mul_sin : d ≤ 2 * sin d := by
  have hp : 1 / 2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  have hs := (mul_le_mul_of_nonneg_right hp S.turn_pos.le).trans
    (mul_le_sin S.turn_pos.le S.turn_lt_pi_div_two.le)
  linarith only [hs]

theorem turn_sub_sin_mem : d - sin d ∈ Icc 0 (d ^ 3 / 6) := by
  have he := le_of_abs_le (abs_sub_sin_le d)
  rw [abs_of_pos S.turn_pos] at he
  exact ⟨sub_nonneg.mpr (sin_le S.turn_pos.le), he⟩

theorem one_sub_cos_turn_le : 1 - cos d ≤ sin d ^ 2 := by
  have hc := cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans S.turn_pos, S.turn_lt_pi_div_two⟩
  linarith only [sq_le hc.le (cos_le_one d), sin_sq_add_cos_sq d]

theorem loss_error_le : loss h L a - h * cos a ≤ h * sin d := by
  calc
    _ = L * (1 - cos d) := by rw [loss, nextLength]; ring
    _ ≤ L * sin d ^ 2 := mul_le_mul_of_nonneg_left S.one_sub_cos_turn_le S.length_pos.le
    _ = h * sin a * sin d := by rw [sq, ← mul_assoc, S.mul_sin_turn]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right S.h_pos.le (sin_le_one a))
      S.sin_turn_pos.le

end Step

namespace OrdinaryStep

variable {R : ODERootData} {h ℓ L z : ℝ} (S : OrdinaryStep R h ℓ L z)
local notation "η" => h / ℓ
local notation "x" => R.sigma z
local notation "a" => param R z
local notation "d" => turn h L a
local notation "Δz" => phaseInc R h L z
include S

theorem sin_turn : sin d = h * x / L := by rw [S.step.sin_turn, S.sin_param]

theorem sin_turn_le : sin d ≤ η :=
  S.step.sin_turn_le.trans (div_le_div_of_nonneg_left S.mesh.1.le S.scale_pos S.length.1)

theorem turn_le : d ≤ 2 * η :=
  S.step.turn_le_two_mul_sin.trans (mul_le_mul_of_nonneg_left S.sin_turn_le zero_le_two)

theorem turn_error_mem : d - h * x / L ∈ Icc 0 ((2 * η) ^ 3 / 6) := by
  rw [← S.sin_turn]
  obtain ⟨hl, hu⟩ := S.step.turn_sub_sin_mem
  exact ⟨hl, hu.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ S.step.turn_pos.le S.turn_le 3) (by norm_num))⟩

theorem loss_error_mem : loss h L a - h * cos a ∈ Icc 0 (h * η) :=
  ⟨sub_nonneg.mpr S.step.mul_cos_lt_loss.le,
    S.step.loss_error_le.trans (mul_le_mul_of_nonneg_left S.sin_turn_le S.mesh.1.le)⟩

theorem sin_param_sub_turn : sin (a - d) = x - Δz := by
  apply mul_left_cancel₀ S.step.length_pos.ne'
  rw [← S.step.nextLength_mul_sin, mul_sub, S.mul_phaseInc, S.sin_param, loss]
  ring

end OrdinaryStep

end DelaunayDirect.LowerGP
