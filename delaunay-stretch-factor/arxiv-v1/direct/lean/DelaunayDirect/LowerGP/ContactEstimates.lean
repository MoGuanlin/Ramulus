module

public import DelaunayDirect.LowerGP.ContactStop
public import DelaunayDirect.LowerGP.OrdinaryAngle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.ContactFan

open Real Set Filter Topology

variable {R : ODERootData} {B : OrdinaryRun R} {ℓ₀ : ℝ}
local notation "a" => arcsin R.s
local notation "v₀" => (R.s + R.t_star)
local notation "L" => B.length B.stop
local notation "ℓ₁" => OrdinaryRun.scale R ℓ₀ B.z₀
local notation "η" => B.h / ℓ₁

def psi (R : ODERootData) (v : ℝ) : ℝ := v - R.s - sin (arcsin R.s - v)

private theorem s_pos (R : ODERootData) : 0 < R.s :=
  R.control_order.1.trans R.control_order.2.1

theorem param_sub_root (R : ODERootData) :
    arcsin R.s - (R.s + R.t_star) = arcsin R.t_star := by
  have hc := R.contact
  unfold ODE.C at hc
  linarith only [hc]

theorem root_mem (R : ODERootData) : R.s + R.t_star ∈ Ioo 0 (arcsin R.s) := by
  refine ⟨add_pos (s_pos R) R.control_order.1, sub_pos.mp ?_⟩
  rw [param_sub_root]
  exact arcsin_pos.mpr R.control_order.1

theorem psi_root (R : ODERootData) : psi R (R.s + R.t_star) = 0 := by
  rw [psi, param_sub_root, sin_arcsin' (mem_Icc_of_Ioo (abs_lt.mp R.controls_abs.2)),
    add_sub_cancel_left, sub_self]

theorem psi_sub_mem {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    psi R y - psi R x ∈ Icc (y - x) (2 * (y - x)) := by
  have hs := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (sub_nonneg.mpr hy))
    ((sub_le_self a hx).trans (arcsin_le_pi_div_two _)) (sub_le_sub_left hxy a)
  have hu := le_of_abs_le (abs_sin_sub_sin_le (a - x) (a - y))
  rw [abs_of_nonneg (sub_nonneg.mpr (sub_le_sub_left hxy a))] at hu
  unfold psi
  exact ⟨by linarith only [hs], by linarith only [hu]⟩

def radius (B : OrdinaryRun R) : ℝ := B.length B.stop / (2 * R.s)

theorem two_mul_radius (B : OrdinaryRun R) :
    2 * radius B = B.length B.stop / R.s := by
  rw [radius, div_mul_eq_div_div_swap, mul_div_cancel₀ _ two_ne_zero]

theorem length_eq_radius_mul_sin (B : OrdinaryRun R) (i : ℕ) :
    length B i = 2 * radius B * sin (a - i * d B) := by
  rw [length_eq, two_mul_radius, div_mul_eq_mul_div]

variable (W : OrdinaryPath B)
local notation "j" => stop W
local notation "r" => W.slack B.stop

def normalizedTest (i : ℕ) : ℝ :=
  ((labels W i).B - (labels W i).A - length B i) * (R.s / L)

section

variable (V : B.Valid ℓ₀)
include V

theorem radius_mem : radius B ∈ Icc (ℓ₁ / (2 * R.s)) (1 / R.s) := by
  have hp := (mul_pos zero_lt_two (s_pos R)).le
  obtain ⟨hl, hu⟩ := V.length_mem le_rfl
  refine ⟨div_le_div_of_nonneg_right hl hp, (div_le_div_of_nonneg_right hu hp).trans_eq ?_⟩
  rw [div_mul_eq_div_div, div_self two_ne_zero]

theorem radius_pos : 0 < radius B :=
  (div_pos V.initial.scale_pos (mul_pos zero_lt_two (s_pos R))).trans_le (radius_mem V).1

theorem sin_d : sin (d B) = B.h * (R.s / L) := by
  rw [d, (step V).sin_turn, sin_param, mul_div_assoc]

theorem mesh_eq : B.h = 2 * radius B * sin (d B) := by
  rw [two_mul_radius, div_mul_eq_mul_div, d, (step V).mul_sin_turn, sin_param,
    mul_div_cancel_right₀ _ (s_pos R).ne']

theorem scaled_length (i : ℕ) : length B i * (R.s / L) = sin (a - i * d B) := by
  rw [length_eq, ← mul_div_assoc, div_mul_cancel₀ _ (s_pos R).ne',
    mul_div_cancel_left₀ _ (step V).length_pos.ne']

theorem normalizedTest_nonpos_iff (i : ℕ) :
    normalizedTest W i ≤ 0 ↔ (labels W i).B - (labels W i).A ≤ length B i := by
  rw [normalizedTest, ← zero_mul (R.s / L),
    mul_le_mul_iff_left₀ (div_pos (s_pos R) (step V).length_pos), sub_nonpos]

theorem normalizedTest_eq (i : ℕ) :
    normalizedTest W i = i * sin (d B) - R.s - sin (a - i * d B) + r * (R.s / L) := by
  rw [normalizedTest, sin_d V, ← scaled_length V i, OrdinaryPath.slack, Ends.slack,
    sub_mul L, mul_div_cancel₀ _ (step V).length_pos.ne']
  simp only [labels]
  ring

theorem sin_d_le : sin (d B) ≤ η :=
  (step V).sin_turn_le.trans
    (div_le_div_of_nonneg_left V.mesh.1.le V.initial.scale_pos (V.length_mem le_rfl).1)

theorem d_le : d B ≤ 2 * η :=
  (step V).turn_le_two_mul_sin.trans (mul_le_mul_of_nonneg_left (sin_d_le V) zero_le_two)

theorem mul_sub_sin_mem {i : ℕ} (hi : i * d B ≤ a) :
    i * (d B - sin (d B)) ∈ Icc 0 ((2 * η) ^ 2 / 3) := by
  obtain ⟨hl, hu⟩ := (step V).turn_sub_sin_mem
  have hv : i * d B ≤ 2 := by linarith only [hi, (step V).a_le, pi_lt_four]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hl, ?_⟩
  calc
    _ ≤ i * (d B ^ 3 / 6) := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
    _ = i * d B * d B ^ 2 / 6 := by ring
    _ ≤ 2 * (2 * η) ^ 2 / 6 := div_le_div_of_nonneg_right
      (mul_le_mul hv (pow_le_pow_left₀ (d_mem V).1.le (d_le V) 2)
        (sq_nonneg _) zero_le_two) (by norm_num)
    _ = _ := by ring

theorem scaled_slack_mem : r * (R.s / L) ∈ Ico 0 (3 * η) := by
  have hp := div_pos (s_pos R) (step V).length_pos
  obtain ⟨hl, hu⟩ := W.slack_mem V le_rfl
  refine ⟨mul_nonneg hl hp.le, (mul_lt_mul_of_pos_right hu hp).trans_le ?_⟩
  rw [mul_assoc, ← sin_d V]
  exact mul_le_mul_of_nonneg_left (sin_d_le V) (by norm_num)

theorem psi_sub_test_mem {i : ℕ} (hi : i * d B ≤ a) :
    psi R (i * d B) - normalizedTest W i ∈ Ioc (-(3 * η)) ((2 * η) ^ 2 / 3) := by
  obtain ⟨hl, hu⟩ := mul_sub_sin_mem V hi
  obtain ⟨hr, hr'⟩ := scaled_slack_mem W V
  rw [psi, normalizedTest_eq W V]
  exact ⟨by linarith only [hl, hr'], by linarith only [hu, hr]⟩

theorem psi_stop_le : psi R (j * d B) ≤ (2 * η) ^ 2 / 3 := by
  have ht := (normalizedTest_nonpos_iff W V j).mpr (stop_greatest W V).1.2
  exact ((le_sub_self_iff _).mpr ht).trans (psi_sub_test_mem W V (angle_mem W V).2.le).2

theorem angle_sub_root_le : j * d B - v₀ ≤ (2 * η) ^ 2 / 3 := by
  rcases le_total (j * d B) v₀ with h | h
  · exact (sub_nonpos.mpr h).trans (div_nonneg (sq_nonneg _) (by norm_num))
  have hm := (psi_sub_mem (root_mem R).1.le h (angle_mem W V).2.le).1
  rw [psi_root, sub_zero] at hm
  exact hm.trans (psi_stop_le W V)

private theorem quadratic_lt_ratio : (2 * η) ^ 2 / 3 < η := by
  have hp := div_pos V.mesh.1 V.initial.scale_pos
  linarith only [hp, mul_lt_mul_of_pos_right V.mesh_ratio_lt hp]

variable (hsmall : 3 * (B.h / OrdinaryRun.scale R ℓ₀ B.z₀) ≤ arcsin R.t_star)
include hsmall

theorem next_angle_lt : (j + 1 : ℕ) * d B < a := by
  rw [Nat.cast_succ, add_mul, one_mul]
  linarith only [angle_sub_root_le W V, quadratic_lt_ratio V, d_le V,
    param_sub_root R, hsmall]

theorem next_label_fails_of_small :
    length B (j + 1) < (labels W (j + 1)).B - (labels W (j + 1)).A :=
  next_label_fails W V (next_angle_lt W V hsmall)

theorem psi_next_gt : -(3 * η) < psi R ((j + 1 : ℕ) * d B) := by
  have ht : 0 < normalizedTest W (j + 1) := by
    rw [← not_le, normalizedTest_nonpos_iff W V]
    exact not_le.mpr (next_label_fails_of_small W V hsmall)
  exact (psi_sub_test_mem W V (next_angle_lt W V hsmall).le).1.trans (sub_lt_self _ ht)

theorem angle_sub_root_mem : j * d B - v₀ ∈ Ioc (-(5 * η)) ((2 * η) ^ 2 / 3) := by
  refine ⟨?_, angle_sub_root_le W V⟩
  have hn : -(3 * η) < (j + 1 : ℕ) * d B - v₀ := by
    rcases le_total v₀ ((j + 1 : ℕ) * d B) with h | h
    · have hp := div_pos V.mesh.1 V.initial.scale_pos
      exact (neg_lt_zero.mpr (mul_pos (by norm_num) hp)).trans_le (sub_nonneg.mpr h)
    have hx := mul_nonneg (Nat.cast_nonneg (j + 1)) (d_mem V).1.le
    have hm := (psi_sub_mem hx h (root_mem R).2.le).1
    rw [psi_root] at hm
    linarith only [hm, psi_next_gt W V hsmall]
  rw [Nat.cast_succ, add_mul, one_mul] at hn
  linarith only [hn, d_le V]

theorem abs_angle_sub_root_lt : |j * d B - v₀| < 5 * η := by
  obtain ⟨hl, hu⟩ := angle_sub_root_mem W V hsmall
  have hp := div_pos V.mesh.1 V.initial.scale_pos
  exact abs_lt.mpr ⟨hl, (hu.trans_lt (quadratic_lt_ratio V)).trans_le
    (le_mul_of_one_le_left hp.le (by norm_num))⟩

end

end DelaunayDirect.LowerGP.ContactFan
