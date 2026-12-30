module

public import DelaunayDirect.LowerGP.InitialStop
public import DelaunayDirect.LowerNumericInterface.Angles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

def energy (R : ODERootData) (M X L z : ℝ) : ℝ :=
  M - R.U_star * X + L / 2 * R.f z

namespace InitialFan

variable (R : ODERootData) {h : ℝ} (hh : h ∈ Ioc 0 (1 / 2))
local notation "m" => stop h
local notation "v" => ((m : ℝ) * d h)
local notation "M" => Ends.mean (labels h m)

private theorem D_between {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) :
    R.D ∈ Icc (min x (cos x)) (max x (cos x)) := by
  rcases le_total x R.D with hle | hle
  · have hc := cos_le_cos_of_nonneg_of_le_pi hx.1
      (by linarith only [R.D_mem.2, two_le_pi]) hle
    rw [R.cos_D] at hc
    exact ⟨(min_le_left ..).trans hle, hc.trans (le_max_right ..)⟩
  · have hc := cos_le_cos_of_nonneg_of_le_pi R.D_mem.1.le
      (hx.2.trans (half_le_self pi_pos.le)) hle
    rw [R.cos_D] at hc
    exact ⟨(min_le_right ..).trans hc, hle.trans (le_max_left ..)⟩

section
include hh

theorem d_le : d h ≤ h := by
  obtain ⟨hd, hd'⟩ := d_mem hh
  have hc : 1 / 2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  have hs := (mul_le_mul_of_nonneg_right hc hd.le).trans (mul_le_sin hd.le hd'.le)
  rw [sin_d hh] at hs
  linarith only [hs]

private theorem mul_sub_sin_mem {t : ℝ} (ht : 0 ≤ t) (ht' : t * d h ≤ π / 2) :
    t * (d h - sin (d h)) ∈ Icc 0 (h ^ 2 / 3) := by
  have hd := (d_mem hh).1.le
  have he := le_of_abs_le (abs_sub_sin_le (d h))
  rw [abs_of_nonneg hd] at he
  have hv : t * d h ≤ 2 := by linarith only [ht', pi_lt_four]
  refine ⟨mul_nonneg ht (sub_nonneg.mpr (sin_le hd)), ?_⟩
  calc
    _ ≤ t * (d h ^ 3 / 6) := mul_le_mul_of_nonneg_left he ht
    _ = t * d h * d h ^ 2 / 6 := by ring
    _ ≤ 2 * h ^ 2 / 6 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hv (pow_le_pow_left₀ hd (d_le hh) 2) (sq_nonneg _) zero_le_two) (by norm_num)
    _ = h ^ 2 / 3 := by ring

theorem angle_sub_mean_eq : v - M = m * (d h - sin (d h)) := by
  rw [mean_eq, sin_d hh]
  ring

theorem angle_sub_mean_mem : v - M ∈ Icc 0 (h ^ 2 / 3) := by
  rw [angle_sub_mean_eq hh]
  exact mul_sub_sin_mem hh (Nat.cast_nonneg _) (angle_mem hh).2.le

theorem cos_sub_mean_mem : cos v - M ∈ Ico 0 h := by
  have hs := slack_mem hh
  rw [length_eq] at hs
  rw [mean_eq]
  exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩

private theorem quadratic_lt_mesh : h ^ 2 / 3 < h := by
  have ht : h < 3 := by linarith only [hh.2]
  rw [sq, div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
  exact mul_lt_mul_of_pos_left ht hh.1

theorem mean_sub_D_mem : M - R.D ∈ Ioc (-h) 0 := by
  obtain ⟨h₁, h₂⟩ := angle_sub_mean_mem hh
  obtain ⟨h₃, h₄⟩ := cos_sub_mean_mem hh
  obtain ⟨hl, hu⟩ := D_between R (Ioo_subset_Icc_self (angle_mem hh))
  have hD : R.D < h + M := hu.trans_lt (max_lt
    (sub_lt_iff_lt_add.mp (h₂.trans_lt (quadratic_lt_mesh hh))) (sub_lt_iff_lt_add.mp h₄))
  exact ⟨by linarith only [hD],
    sub_nonpos.mpr ((le_min (sub_nonneg.mp h₁) (sub_nonneg.mp h₃)).trans hl)⟩

theorem angle_sub_D_mem : v - R.D ∈ Ioc (-h) (h ^ 2 / 3) := by
  obtain ⟨h₁, h₂⟩ := angle_sub_mean_mem hh
  obtain ⟨h₃, h₄⟩ := mean_sub_D_mem R hh
  exact ⟨by linarith only [h₁, h₃], by linarith only [h₂, h₄]⟩

theorem abs_angle_sub_D_le : |v - R.D| ≤ h := by
  obtain ⟨hl, hu⟩ := angle_sub_D_mem R hh
  exact abs_le.mpr ⟨hl.le, hu.trans (quadratic_lt_mesh hh).le⟩

theorem abs_phase_error_le : |-v - (-R.D)| ≤ h := by
  rw [neg_sub_neg, abs_sub_comm]
  exact abs_angle_sub_D_le R hh

theorem abs_length_sub_le : |length h m - 2 * R.D| ≤ 2 * h := by
  have hc := abs_cos_sub_cos_le v R.D
  rw [R.cos_D] at hc
  rw [length_eq, ← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  exact mul_le_mul_of_nonneg_left (hc.trans (abs_angle_sub_D_le R hh)) zero_le_two

theorem energy_eq :
    energy R M (points h m).midX (length h m) (-R.D) =
      M - cos v + R.U_star * cos v * (sin R.D - sin v) := by
  rw [energy, midX_eq hh le_rfl, length_eq, R.f_initial]
  ring

theorem abs_energy_le :
    |energy R M (points h m).midX (length h m) (-R.D)| ≤ (1 + R.U_star) * h := by
  have hp := (zero_lt_one.trans R.price_bounds.1).le
  have hs := abs_sin_sub_sin_le R.D v
  rw [abs_sub_comm R.D] at hs
  have hm : |M - cos v| ≤ h := by
    rw [abs_sub_comm, abs_of_nonneg (cos_sub_mean_mem hh).1]
    exact (cos_sub_mean_mem hh).2.le
  rw [energy_eq R hh, add_mul, one_mul]
  refine (abs_add_le _ _).trans (add_le_add hm ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul (mul_le_of_le_one_right hp (abs_cos_le_one _))
    (hs.trans (abs_angle_sub_D_le R hh)) (abs_nonneg _) hp

theorem entry_step : Step h (length h m) (arcsin (R.sigma (-R.D))) := by
  have hx := R.state (-R.D) ⟨le_rfl, R.p_mem.1⟩
  exact ⟨hh.1, (by linarith only [hh.2] : h < 1).trans_le (length_mem hh le_rfl).1,
    arcsin_pos.mpr hx.1, arcsin_le_pi_div_two _⟩

theorem entry_phase_lt (hp : h ≤ R.p - (-R.D)) :
    -R.D + R.sigma (-R.D) * loss h (length h m) (arcsin (R.sigma (-R.D))) /
      length h m < R.p := by
  have hx := R.state (-R.D) ⟨le_rfl, R.p_mem.1⟩
  obtain ⟨h₀, h₁⟩ := (entry_step R hh).loss_mem
  apply lt_sub_iff_add_lt'.mp
  exact ((div_le_self (mul_pos hx.1 h₀).le (length_mem hh le_rfl).1).trans
    (mul_le_of_le_one_left h₀.le hx.2.le)).trans_lt (h₁.trans_le hp)

theorem entry_angle_lt (hgap : h ≤ arcsin R.sigma_0 - (π / 2 - R.D)) :
    (points h m).oppositeAngle (points h (m - 1)).A < arcsin (R.sigma (-R.D)) := by
  rw [last_angle hh, R.initial]
  linarith only [hgap, (angle_sub_D_mem R hh).1]

theorem entry_hinge_strict (hgap : h ≤ arcsin R.sigma_0 - (π / 2 - R.D)) (side : Side) :
    (points h m).oppositeAngle (points h (m - 1)).A +
      (points h m).oppositeAngle (((points h m).step side h (length h m)
        (arcsin (R.sigma (-R.D))) (-v) 1).moving side) < π := by
  rw [(active hh le_rfl).oppositeAngle_old (entry_step R hh) side,
    ← lt_sub_iff_add_lt, sub_sub_cancel]
  exact entry_angle_lt R hh hgap

end

theorem eventually_first_entry :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      let i := stop t
      let L := length t i
      let a := arcsin (R.sigma (-R.D))
      let P := points t i
      Step t L a ∧ -R.D + R.sigma (-R.D) * loss t L a / L < R.p ∧
        (labels t i).slack L < 2 * t ∧
        P.oppositeAngle (points t (i - 1)).A +
          P.oppositeAngle (P.step .B t L a (-(i * d t)) 1).B < π := by
  have hp := R.phase_order.1.trans R.phase_order.2.1
  filter_upwards [Ioc_mem_nhdsGT (half_pos (zero_lt_one : (0 : ℝ) < 1)),
    Ioc_mem_nhdsGT (sub_pos.mpr hp), Ioc_mem_nhdsGT (sub_pos.mpr R.lower_entry_angles.1)]
    with t ht ht' hgap
  exact ⟨entry_step R ht, entry_phase_lt R ht ht'.2, (stop_slack ht).2,
    entry_hinge_strict R ht hgap.2 .B⟩

end InitialFan

end DelaunayDirect.LowerGP
