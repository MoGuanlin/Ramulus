module

public import DelaunayDirect.LowerGP.OrdinarySummation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Finset OrdinaryStep

theorem Side.abs_sign (m : Side) : |m.sign| = 1 := by
  cases m <;> simp [sign]

theorem abs_sub_le_of_inc_error (f g : ℕ → ℝ) {n : ℕ} {M E : ℝ}
    (hg : |∑ i ∈ range n, g i| ≤ M)
    (he : ∀ i < n, |f (i + 1) - f i - g i| ≤ E) :
    |f n - f 0| ≤ M + n * E := by
  have hs : |f n - f 0 - ∑ i ∈ range n, g i| ≤ n * E := by
    rw [← sum_range_sub f n, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_card_nsmul _ _ E (fun i hi => he i (mem_range.mp hi))).trans_eq
      (by rw [card_range, nsmul_eq_mul])
  exact (sub_le_iff_le_add'.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add hg hs)

variable {R : ODERootData} {B : OrdinaryRun R} {ℓ₀ : ℝ} {n : ℕ}
local notation "ℓ₁" => OrdinaryRun.scale R ℓ₀ B.z₀
local notation "η" => B.h / ℓ₁

namespace OrdinaryPath

variable (W : OrdinaryPath B) (i : ℕ)
local notation "x" => R.sigma (B.phase i)
local notation "L" => B.length i
local notation "d" => turn B.h L (param R (B.phase i))

theorem angle_error_inc_eq :
    (W.angle (i + 1) - B.phase (i + 1)) - (W.angle i - B.phase i) -
      x / L * (W.slack (i + 1) - W.slack i) =
        (W.move i).sign * (d - B.h * x / L) := by
  rw [W.angle_succ, B.phase_succ, W.slack_inc, phaseInc]
  ring

variable {i} (V : B.Valid ℓ₀)
include V

theorem abs_angle_error_inc_le (hi : i ≤ B.stop) :
    |(W.angle (i + 1) - B.phase (i + 1)) - (W.angle i - B.phase i) -
      x / L * (W.slack (i + 1) - W.slack i)| ≤ (2 * η) ^ 3 / 6 := by
  obtain ⟨hl, hu⟩ := (V.ordinaryStep hi).turn_error_mem
  rw [W.angle_error_inc_eq, abs_mul, Side.abs_sign, one_mul, abs_of_nonneg hl]
  exact hu

theorem abs_angle_error_change_le (hn : n ≤ B.stop) :
    |(W.angle n - B.phase n) - (W.θ₀ - B.z₀)| ≤
      3 * η + n * ((2 * η) ^ 3 / 6) := by
  rw [← mul_div_assoc]
  exact abs_sub_le_of_inc_error (fun j => W.angle j - B.phase j)
    (fun j => R.sigma (B.phase j) / B.length j * (W.slack (j + 1) - W.slack j))
    (W.abs_sum_sigma_div_length_mul_slack_inc_le V hn)
    (fun _ hj => W.abs_angle_error_inc_le V (hj.le.trans hn))

end OrdinaryPath

namespace OrdinaryRun

def boundaryLengthBound (R : ODERootData) (z₀ : ℝ) : ℝ := (R.p - z₀) / gain 1

def angleDriftBound (R : ODERootData) (ℓ₀ z₀ : ℝ) : ℝ :=
  let ℓ := scale R ℓ₀ z₀
  3 / ℓ + boundaryLengthBound R z₀ / (3 * ℓ ^ 2)

namespace Valid

variable (V : B.Valid ℓ₀)
include V

theorem count_mul_mesh_le (hn : n ≤ B.stop) :
    n * B.h ≤ boundaryLengthBound R B.z₀ := by
  have hg : B.h * gain 1 = gain B.h := by unfold gain; ring
  rw [boundaryLengthBound, le_div_iff₀ (gain_pos one_pos), mul_assoc, hg]
  exact (le_div_iff₀ (gain_pos V.mesh.1)).mp (V.count_le (V.mem_iff_le_stop.mpr hn))

theorem mesh_ratio_lt : η < 1 / 4 :=
  (div_lt_iff₀ V.initial.scale_pos).mpr (by linarith only [V.mesh.2])

theorem count_mul_turn_error_le (hn : n ≤ B.stop) :
    n * ((2 * η) ^ 3 / 6) ≤ boundaryLengthBound R B.z₀ / (3 * ℓ₁ ^ 2) * B.h := by
  have he : (2 * η) ^ 3 / 6 ≤ η ^ 2 / 3 := by
    rw [show (2 * η) ^ 3 / 6 = 4 * η * (η ^ 2 / 3) by ring]
    exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (by norm_num))
      (by linarith only [V.mesh_ratio_lt])
  calc
    _ ≤ n * (η ^ 2 / 3) := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = n * B.h / (3 * ℓ₁ ^ 2) * B.h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (V.count_mul_mesh_le hn)
      (mul_nonneg (by norm_num) (sq_nonneg _))) V.mesh.1.le

end Valid

end OrdinaryRun

namespace OrdinaryPath

open OrdinaryRun

variable (W : OrdinaryPath B) (V : B.Valid ℓ₀)
include V

theorem abs_angle_error_change_le_mesh (hn : n ≤ B.stop) :
    |(W.angle n - B.phase n) - (W.θ₀ - B.z₀)| ≤ angleDriftBound R ℓ₀ B.z₀ * B.h := by
  rw [angleDriftBound, add_mul, div_mul_eq_mul_div, mul_div_assoc]
  exact (W.abs_angle_error_change_le V hn).trans
    (add_le_add le_rfl (V.count_mul_turn_error_le hn))

variable {A : ℝ} (h₀ : |W.θ₀ - B.z₀| ≤ A * B.h)
include h₀

theorem abs_angle_sub_phase_le (hn : n ≤ B.stop) :
    |W.angle n - B.phase n| ≤ (A + angleDriftBound R ℓ₀ B.z₀) * B.h := by
  rw [add_mul]
  exact (sub_le_iff_le_add'.mp (abs_sub_abs_le_abs_sub _ _)).trans
    (add_le_add h₀ (W.abs_angle_error_change_le_mesh V hn))

theorem abs_angle_stop_sub_p_lt :
    |W.angle B.stop - R.p| < (A + angleDriftBound R ℓ₀ B.z₀ + 1 / ℓ₁) * B.h := by
  rw [add_mul, div_mul_eq_mul_div, one_mul]
  refine (abs_sub_le _ (B.phase B.stop) _).trans_lt
    (add_lt_add_of_le_of_lt (W.abs_angle_sub_phase_le V h₀ le_rfl) ?_)
  rw [abs_sub_comm, abs_of_nonneg V.gap_mem.1]
  exact V.gap_mem.2

end OrdinaryPath

end DelaunayDirect.LowerGP
